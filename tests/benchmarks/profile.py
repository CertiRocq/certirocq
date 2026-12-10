#!/usr/bin/env python3
"""Self samples of a samply profile (recorded with --save-only --unstable-presymbolicate),
by function and by category.

usage: profile.py PROFILE.json.gz [GENERATED.c ...] [--top N]
                  [--categories compiler|checker [--csv KEY PROGRAM]] [--inclusive]

Lists the N functions with the most self samples (idle threads left out). The anonymous
functions of the generated C (y_, f_case_, ...) are shown with the closest named function
defined before them in GENERATED.c, and the categories use that name too.

--categories groups the samples into the categories of the compiler or of the checker;
--csv prints them as rows KEY<i>,PROGRAM,category,samples,pct,total_samples.
--inclusive counts, for each function, the samples where it is anywhere on the stack.
"""
import argparse, bisect, collections, gzip, json, re

ap = argparse.ArgumentParser()
ap.add_argument('profile')
ap.add_argument('cfiles', nargs='*')
ap.add_argument('--top', type=int, default=30)
ap.add_argument('--categories', choices=['compiler', 'checker'])
ap.add_argument('--csv', nargs=2, metavar=('KEY', 'PROGRAM'))
ap.add_argument('--inclusive', action='store_true')
a = ap.parse_args()

p = json.load(gzip.open(a.profile))
syms = json.load(open(a.profile[:-3] + '.syms.json'))
strs = syms['string_table']
bylib = {}
for d in syms['data']:
    tab = sorted(d['symbol_table'], key=lambda e: e['rva'])
    bylib[d['code_id'].upper()] = ([e['rva'] for e in tab], tab)

def symbol(lib, addr):
    if lib is None or lib.get('codeId', '').upper() not in bylib: return '?'
    rvas, tab = bylib[lib['codeId'].upper()]
    i = bisect.bisect_right(rvas, addr) - 1
    if i >= 0 and addr < tab[i]['rva'] + tab[i]['size'] + 64:
        return strs[tab[i]['symbol']]
    return '?'

# The closest named function of each generated function
anon = ('y', 'second', 'eta', 'f_case', 'reccall', 'spec', 'body', '')
def base(f):
    return re.sub(r'_\d+$', '', re.sub(r'_(uncurried|known|wrapper|clo)', '', f))
named = {}
for c in a.cfiles:
    cur = '?'
    for m in re.finditer(r'^value ([A-Za-z_0-9$]+)\(struct thread_info \*\$tinfo', open(c).read(), re.M):
        f = m.group(1)
        if base(f) not in anon: cur = f
        named[f] = cur

idle = re.compile(r'__semwait_signal|__ulock_wait|nanosleep|__psynch|mach_msg|kevent|__select|__wait4|^poll$|__workq|_pthread_cond_wait|__sigsuspend')
funs = collections.Counter(); libs = collections.Counter(); tot = 0; idle_n = 0
for t in p['threads']:
    st, ft, fu, rt = t['stackTable'], t['frameTable'], t['funcTable'], t['resourceTable']
    s = t['samples']; w = s.get('weight') or [1] * s['length']
    cache, scache = {}, {}
    def frame(fr):
        if fr not in cache:
            res = fu['resource'][ft['func'][fr]]
            lib = p['libs'][rt['lib'][res]] if res is not None and res >= 0 and rt['lib'][res] is not None else None
            cache[fr] = (symbol(lib, ft['address'][fr]), lib['name'] if lib else '?')
        return cache[fr]
    def onstack(stack):  # the functions anywhere on the stack, once each
        if stack not in scache:
            fs, x = set(), stack
            while x is not None:
                f, l = frame(st['frame'][x]); fs.add((f.lstrip('_'), l)); x = st['prefix'][x]
            scache[stack] = fs
        return scache[stack]
    for k, stack in enumerate(s['stack']):
        if stack is None: continue
        name, ln = frame(st['frame'][stack])
        n = w[k] if w[k] is not None else 1
        if idle.search(name): idle_n += n; continue
        tot += n; libs[ln] += n
        if a.inclusive:
            for f in onstack(stack): funs[f] += n
        else: funs[(name.lstrip('_'), ln)] += n

# Categories: the code of Rocq, OCaml and the system is told apart by its library; the
# rest (the plugins of the compiled programs, GMP, memcpy...) by function names
rules = {
 'compiler': [
  ('Garbage collection', r'do_generation|garbage_collect|forward|scan_'),
  ('Trees of positives (setp, getp, ins, remp, max_elt)', r'^(setp|getp|set0|ins|remp|max_elt|y_known_105|remove|get|set)_'),
  ('Free variables and occurrences', r'^(occurs_in|exp_fv|occ|fundefs_fv|fv)'),
  ('Shrink: census and contraction', r'^(update_census|precontract|contract|Fix_F_sub|census)'),
  ('Inlining', r'^inline'),
  ('Bytestrings (append, compare)', r'^(bs_|append|compare_uncurried_known_86)'),
 ],
 'checker': [
  ('Garbage collection', r'do_generation|garbage_collect|forward|scan_'),
  ('Universes: sets and maps (add, mem, fold, remove_min, partition, filter, union)', r'^(add|mem|fold|remove_min|partition|filter|union|join|split|elements|find|cons|map_option_out|fold_right|fold_left)'),
  ('Name comparison in the reader (prim_string_compare, modpath_eqb)', r'prim_string_compare|modpath_eqb|spec_known_353'),
  ('Conversion and typing (eqb_term, subst, lift, infer)', r'^(eqb_term|subst|lift|infer|reduce|whnf|instantiate|subst_instance)'),
 ]}
# What the rules leave, by library: the OCaml plugins of the compiled programs
by_lib = {
 'compiler': [('Printing the C (PrintClight, in OCaml)', r'certirocq_vanilla_plugin')],
 'checker': [('Reading and quoting the .vo files (VoReader, other)', r'voreader')]}
SYSTEM = 'Rocq and OCaml, system'
OCAML_GC = 'OCaml garbage collection'
ocaml_gc = r'do_some_marking|pool_sweep|caml_shared_try_alloc|oldify|caml_major|caml_minor|caml_empty_minor|mark_slice|sweep|try_update_object_header|caml_alloc_shr|caml_darken|ephe_|caml_call_gc|caml_poll_gc|caml_stw'
def system(lib):
    return lib in ('rocq', 'rocqworker', 'certirocq') or (
        lib.startswith('lib') and 'gmp' not in lib and lib != 'libsystem_platform.dylib')

if a.categories:
    c = collections.Counter()
    for (f, lib), n in funs.items():
        if system(lib): c[OCAML_GC if re.search(ocaml_gc, f) else SYSTEM] += n; continue
        b = named.get(f, f)
        k = next((k for k, r in rules[a.categories] if re.search(r, f) or re.search(r, b)), None)
        c[k or next((k for k, r in by_lib[a.categories] if re.search(r, lib)), 'Rest')] += n
    if a.csv:
        key, prog = a.csv
        print('key,program,category,samples,pct,total_samples')
        for i, (k, n) in enumerate(c.most_common()):
            print(f'{key}{i+1},"{prog}","{k}",{n},{100*n/tot:.1f},{tot}')
    else:
        print(f'samples {tot} (idle {idle_n})')
        for k, n in c.most_common(): print(f'{n:8d} {100*n/tot:5.1f}%  {k}')
else:
    print(f'samples {tot} (idle {idle_n})')
    for l, n in libs.most_common(8): print(f'  lib {l}: {n} ({100*n/tot:.1f}%)')
    for (f, l), n in funs.most_common(a.top):
        print(f'{n:8d} {100*n/tot:5.1f}%  {f}  [{named.get(f, "")}]  ({l})')
