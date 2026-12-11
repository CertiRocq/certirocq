# Benchmarks of the compilers and checkers

Scripts that time and profile the compilers and checkers of a built checkout, with the
bootstrapped plugins (`bootstrap/`), through the `certirocq` command.

- `suite.sh LABEL`: the whole suite: rounds of certirocqc compiling itself and of the
  checkers on `Stdlib.ZArith.BinInt`, samply profiles of the remap compiler and checker,
  and the medians as CSV files. Its header lists the variables that configure it.
- `bench.sh MODE TAG ...`: one run (`self`, `check`, `prof` or `chkprof`), or one stress
  test (`stress`, `stressprof`).
- `stress/Monads.v`, `stress.txt`: stress tests of the monadic style, for the
  optimisations of the calls through instances (instance specialization and its static
  argument transformation): loops of binds in `compM`. `bench.sh stress TAG PROGRAM
  OPTIONS...` compiles one with the extracted compiler, prints the median of the times of
  `RUNS` runs (default 5), and counts the binds, closures and functions of its IR
  (`certirocq compile show-ir`); `stressprof` records one run with samply.
- `workloads.txt`: the self-compiles, `certirocq emit -v --time` of certirocqc with the
  options of each:
  - `ext_O1`, `ext_O2`: the extracted compiler, CertiRocq.Plugin (`--compiler ocaml`);
    `ext_O1_anf` also times each λANF pass (`--time-anf`);
  - `van_O1`, `van_O2`: the vanilla plugin (`--compiler vanilla-ocaml`), not in the
    default suite;
  - `boot_O1`, `boot_O2`: the bootstrapped compiler compiled by the verified pipeline;
  - `remap_O1`, `remap_O2`: the one compiled with remapped inductives (unverified).

  The time of a self-compile is the one the command prints with `--time`, of the
  compilation without the loading of the library, as `Time CertiRocq Compile` gave it.
- `summarize.py OUT LABEL`: the medians of the runs, the phases of the extracted compiler
  and its λANF passes.
- `profile.py PROFILE.json.gz GENERATED.c...`: self samples by function, or by category
  (`--categories compiler|checker`).

The runs use the nix environment of the checkout (`.nix/env-exec`, through `cachix
watch-exec metarocq` when cachix is installed), with its MetaRocq, from a clean
environment, with only the CertiRocq installed in the build tree on the load paths.
Build first, e.g.:

```sh
dune build rocq-certirocq.install rocq-certirocq-vanilla.install rocq-certirocq-cli.install \
  rocq-certirocqc.install \
  rocq-certirocqchk.install rocq-voreader.install rocq-voreader-plugin.install
```

The generated C is compiled with `-fno-omit-frame-pointer`, so that samply sees the call
stacks. Show a profile with `samply load _bench/profiles/TAG.json.gz`.
