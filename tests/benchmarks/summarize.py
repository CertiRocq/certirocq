#!/usr/bin/env python3
"""Medians of the runs of suite.sh, as CSV files.

usage: summarize.py OUT LABEL

Reads OUT/runs/LABEL-NAME-I.log and writes, in OUT/csv:
  LABEL-runs.csv        per run NAME: median, min and max time (s), runs, peak memory (GB),
                        instructions (billions); the compilation (certirocq emit --time,
                        without loading the library) for the self-compiles, the checker (Time taken) for the checks
  LABEL-ext_phases.csv  the phases of the extracted compiler at -O 1 (ext_O1)
  LABEL-anf_passes.csv  its λANF passes (ext_O1_anf, compiled with --time-anf)
"""
import csv, glob, os, re, statistics, sys

out, label = sys.argv[1], sys.argv[2]
os.makedirs(f'{out}/csv', exist_ok=True)
num = lambda s: float(s.replace(',', '.'))

STAGES = ('LambdaBoxEAst', 'LambdaANF ANF', 'LambdaANF Pipeline', 'Codegen')
def grab(log):
    t = open(log).read()
    d = {}
    # certirocq emit --time (Finished transaction: the Time of the former .v workloads)
    m = re.findall(r'(?:certirocq: compiled \S+ in|Finished transaction in) ([0-9.]+)', t)
    d['command'] = float(m[-1]) if m else None
    m = re.findall(r'Time taken ([0-9.]+)', t); d['checker'] = float(m[-1]) if m else None
    m = re.search(r'([0-9.,]+) real', t); d['real'] = num(m[1]) if m else None
    m = re.search(r'([0-9]+)\s+instructions retired', t); d['instr'] = int(m[1]) / 1e9 if m else None
    m = re.search(r'([0-9]+)\s+maximum resident', t); d['peak'] = int(m[1]) / 2**30 if m else None
    for k in STAGES:
        m = re.findall(r'Time elapsed in ' + k + r':\s+([0-9.]+)', t); d[k] = float(m[-1]) if m else None
    m = re.search(r'^erasure executed in: ([0-9.e-]+)s', t, re.M); d['erasure'] = float(m[1]) if m else None
    m = re.search(r'^eta-expansion of λ□ programs executed in: ([0-9.e-]+)s', t, re.M); d['eta'] = float(m[1]) if m else None
    d['passes'] = [(n, float(s)) for n, s in re.findall(r'Time elapsed in ([^:\n]+):\s+([0-9.]+)', t)
                   if n not in STAGES]
    return d

runs = {}
for f in sorted(glob.glob(f'{out}/runs/{label}-*-[0-9]*.log')):
    m = re.fullmatch(re.escape(label) + r'-(.+)-(\d+)\.log', os.path.basename(f))
    if m: runs.setdefault(m[1], []).append(grab(f))

f2 = lambda x, n=2: '' if x is None else f'{x:.{n}f}'
def stats(ds, key):
    xs = [d[key] for d in ds if d.get(key) is not None]
    return (statistics.median(xs), min(xs), max(xs), len(xs)) if xs else (None, None, None, 0)

with open(f'{out}/csv/{label}-runs.csv', 'w') as o:
    o.write('run,time,median_s,min_s,max_s,runs,real_s,peak_gb,instructions_g\n')
    for name, ds in sorted(runs.items()):
        key = 'checker' if name.startswith('chk') else 'command'
        md, lo, hi, n = stats(ds, key)
        o.write(','.join([name, key, f2(md), f2(lo), f2(hi), str(n), f2(stats(ds, 'real')[0]),
                          f2(stats(ds, 'peak')[0]), f2(stats(ds, 'instr')[0], 1)]) + '\n')

def med(ds, fn):
    xs = [fn(d) for d in ds]
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None
def minus(*xs): return None if any(x is None for x in xs) else xs[0] - sum(xs[1:])

if 'ext_O1' in runs:
    phases = [
        ('Quotation and the rest', lambda d: minus(d['command'], *(d[k] for k in STAGES))),
        ('Erasure to λ□ (erasure)', lambda d: d['erasure']),
        ('Erasure to λ□ (eta-expansion)', lambda d: d['eta']),
        ('Erasure to λ□ (other passes)', lambda d: minus(d['LambdaBoxEAst'], d['erasure'], d['eta'])),
        ('ANF conversion', lambda d: d['LambdaANF ANF']),
        ('λANF pipeline', lambda d: d['LambdaANF Pipeline']),
        ('C code generation', lambda d: d['Codegen'])]
    with open(f'{out}/csv/{label}-ext_phases.csv', 'w') as o:
        o.write('order,phase,seconds\n')
        for i, (n, fn) in enumerate(phases):
            o.write(f'{i+1},{n},{f2(med(runs["ext_O1"], fn))}\n')

if 'ext_O1_anf' in runs:
    ds = runs['ext_O1_anf']
    names = [n for n, _ in ds[0]['passes']]
    with open(f'{out}/csv/{label}-anf_passes.csv', 'w') as o:
        o.write('order,pass,seconds\n')
        for i, n in enumerate(names):
            o.write(f'{i+1},{n},{f2(med(ds, lambda d: d["passes"][i][1] if i < len(d["passes"]) else None))}\n')

for x in ('runs', 'ext_phases', 'anf_passes'):
    path = f'{out}/csv/{label}-{x}.csv'
    if os.path.exists(path): print(f'== {path}'); print(open(path).read())
