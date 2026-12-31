# Installing CertiRocq

These instructions build CertiRocq from source inside a dedicated
[opam](https://opam.ocaml.org) switch.

## Prerequisites

- opam 2.1 or later, initialized with `opam init`
  ([installation instructions](https://opam.ocaml.org/doc/Install.html))
- git, GNU make, Python 3 and a C compiler (clang). On macOS, these come with
  the Xcode Command Line Tools (`xcode-select --install`).
- GMP, used by the C runtime (`brew install gmp` on macOS).

## 1. Get the code

```console
$ git clone https://github.com/CertiRocq/certirocq.git
$ cd certirocq
```

## 2. Create an opam switch

Create a switch with OCaml 4.14 and add the Rocq package repository:

```console
$ opam switch create certirocq ocaml-base-compiler.4.14.2
$ eval $(opam env --switch=certirocq --set-switch)
$ opam repo add rocq-released https://rocq-prover.org/opam/released
```

Whenever you open a new terminal, run
`eval $(opam env --switch=certirocq --set-switch)` again to use this switch.

## 3. Pin MetaRocq and vo-checker

CertiRocq currently depends on versions of MetaRocq and of
[vo-checker](https://github.com/MetaRocq/vo-checker) (the .vo reader that
`bootstrap/voreader` compiles) that have not been released yet. Pin MetaRocq
to its `9.1` branch and vo-checker to its `main` branch:

```console
$ opam pin add --no-action -y git+https://github.com/MetaRocq/metarocq.git#9.1
$ opam pin add --no-action -y git+https://github.com/MetaRocq/vo-checker.git#main
```

## 4. Install the dependencies

From the `certirocq/` directory, run:

```console
$ opam install --deps-only -y .
```

This builds Rocq 9.1, MetaRocq, CompCert, WasmCert and the other dependencies
from source, which takes about half an hour on a recent laptop. If opam reports missing system
packages (for example GMP), install them with your system package manager and
run the command again.

## 5. Build CertiRocq

CertiRocq is built with [dune](https://dune.build):

```console
$ dune build
```

This builds the theories, the CertiRocq plugin and its C runtime, the plugin
variant built with vanilla extraction, and the bootstrapped compiler and
checker under `bootstrap/`. To build only some of them, name their packages,
for example `dune build -p rocq-certirocq,rocq-certirocq-vanilla`. Building the
theories is by far the slowest step; dune runs as many jobs in parallel as the
machine has cores.

`make` and `make install` are shortcuts for `dune build` and `dune install`.

## Running the tests

```console
$ make test
```

This is `dune test`: it runs the regression suites under `tests/`, and the tests of
the bootstrapped compiler and checker under `bootstrap/`. They use the plugins from
the build directory, without installing them, and only need the theories of the
compiler, not its proofs. To run a single suite, give its directory:

```console
$ dune test tests/programs
```

Dune only reruns a suite when something it depends on has changed; add `--force` to
rerun it anyway.

`make compiler` (`dune build @@compiler`) builds only the theories that the plugins
need, the plugins and the runtime.
`make voreader-deps` (`dune build @bootstrap/voreader/deps`) also builds the bootstrapped
compiler, without its proofs: the scripts of `bootstrap/voreader` load it from the build
directory, with the theories of the .vo reader, those of
[MetaRocq/vo-checker](https://github.com/MetaRocq/vo-checker), installed.

The Wasm tests under `tests/wasm/` additionally require `node` (the CI uses
Node.js 22).

## Installing CertiRocq (optional)

You don't need this to work on CertiRocq. To install the theories and plugins
into the current switch, run:

```console
$ dune install
```

## Using Nix instead of opam

With [Nix](https://nixos.org), `nix-shell` at the root of the repository gives
a shell with the dependencies of CertiRocq (see `shell.nix`): Rocq 9.1 built
with OCaml 5, the libraries, MetaRocq's 9.1 branch, the VsRocq language
server and pyrocq (`pyrocq-server`, for rocq-mcp). Nothing of it is in the
binary caches, so the first `nix-shell` takes a few hours. Build CertiRocq in
it as in step 5. The shell finds what that build installs in
`_build/install/default`: its `PATH`, `OCAMLPATH` and `ROCQPATH` lead there,
so that the CertiRocq libraries can be used without installing them.

Editors and agents can use that environment without entering the shell:
`.nix/env-exec cmd args` runs a command in it, and setting
`"vsrocq.path": ".nix/vsrocqtop"` in `.vscode/settings.json` makes VS Code
run the language server in it.

`nix-shell --arg ocaml5 false` gives the environment of the Nix CI instead,
with OCaml 4.14 as in CI.

`nix-build` at the root builds and tests CertiRocq with its bootstrapped
compiler and checker, as the `CertiRocq-bootstrap` job of the Nix CI, and
installs the `certirocq` command, which runs without any other setup:

```console
$ nix-build
$ ./result/bin/certirocq eval tests/cli/Programs.v demo1
$ ./result/bin/certirocq compile --target wasm tests/cli/Programs.v list_sum
```

`nix-build --argstr job CertiRocq` builds the theories and plugins alone.

## Troubleshooting

**`Unable to locate library EImplementLazyForce with prefix MetaRocq.Erasure`**:
the switch has a released MetaRocq. Pin it as in step 3 and rerun
`opam install --deps-only -y .`.

**`Compiled library ... makes inconsistent assumptions over library ...`**:
some build files were compiled against older dependencies, for example
before upgrading MetaRocq. The build does not detect this by itself, so clean
everything and build again as in step 5:

```console
$ dune clean
```
