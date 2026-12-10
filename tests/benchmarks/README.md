# Benchmarks of the compilers and checkers

Scripts that time and profile the compilers and checkers of a built checkout, compiled
with the composed build (MetaRocq in `metarocq/`) and with the bootstrapped plugins
(`bootstrap/`).

- `suite.sh LABEL`: the whole suite: rounds of certirocqc compiling itself and of the
  checkers on `Stdlib.ZArith.BinInt`, samply profiles of the remap compiler and checker,
  and the medians as CSV files. Its header lists the variables that configure it.
- `bench.sh MODE TAG ...`: one run (`self`, `check`, `prof` or `chkprof`).
- `workloads/`: the self-compiles:
  - `ext_O1`, `ext_O2`: the extracted compiler (`CertiRocq Compile`); `ext_O1_anf` also
    times each λANF pass (`--time-anf`);
  - `boot_O1`, `boot_O2`: the bootstrapped compiler compiled by the verified pipeline;
  - `remap_O1`, `remap_O2`: the one compiled with remapped inductives (unverified).
- `summarize.py OUT LABEL`: the medians of the runs, the phases of the extracted compiler
  and its λANF passes.
- `profile.py PROFILE.json.gz GENERATED.c...`: self samples by function, or by category
  (`--categories compiler|checker`).

The runs use the nix environment of the checkout (`.nix/env-exec`, through `cachix
watch-exec metarocq` when cachix is installed), from a clean environment, with only the
MetaRocq and CertiRocq installed in the build tree on the load paths. Build first, e.g.:

```sh
dune build rocq-certirocq.install rocq-certirocq-cli.install rocq-certirocqc.install \
  rocq-certirocqchk.install rocq-voreader.install rocq-voreader-plugin.install
```

The generated C is compiled with `-fno-omit-frame-pointer`, so that samply sees the call
stacks. Show a profile with `samply load _bench/profiles/TAG.json.gz`.
