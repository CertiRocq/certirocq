# CertiRocq

<p align="center">
<img width="500" alt="CERTIROCQ_LOGO-logo-1" src="https://github.com/user-attachments/assets/bf3e20f3-7632-4e39-8dea-5871f28971cf" />
</p>

## Overview

[![build](https://github.com/CertiRocq/certirocq/actions/workflows/build.yml/badge.svg)](https://github.com/CertiRocq/certirocq/actions/workflows/build.yml)

![GitHub](https://img.shields.io/github/license/CertiRocq/certirocq)


CertiRocq is a compiler for Gallina, the specification language of the [Rocq Prover](https://rocq-prover.org). CertiRocq targets WebAssembly and Clight, a subset of the C language that can be compiled with any C compiler, including the [CompCert](http://compcert.org) verified compiler.

Large parts of the CertiRocq compiler have been verified whereas others are in the process of being verified.

## Documentation

The [CertiRocq Wiki](https://github.com/certirocq/certirocq/wiki) has instructions for using the [CertiRocq plugin](https://github.com/certirocq/certirocq/wiki/The-CertiRocq-plugin) to compile Gallina to C and interfacing with the generated C code.

You can also find end-to-end examples in [tests/programs/tests.v](tests/programs/tests.v) and [tests/axioms/tests.v](tests/axioms/tests.v).

## Installation Instructions

See [INSTALL.md](INSTALL.md)  for installation instructions.

## Team

Project coordinator: Zoe Paraskevopoulou 

Current team members: Andrew Appel, Yannick Forster, Joomy Korkut, and Matthieu Sozeau.

## Past Members and Contributors

Abhishek Anand, Anvay Grover, John Li, Greg Morrisett, Randy Pollack, Olivier Savary Belanger, Matthew Weaver

## License

CertiRocq is open source and distributed under the [MIT license](LICENSE.md).

### `CertiRocq CompileIO` and CompCert

`CertiRocq CompileIO f` (for `f : A -> B` on first-order types) builds an executable that reads
the printed `a : A` from stdin and prints `f a`. It can be built in two ways.

The proofs import the Rocq development of CompCert (`coq-compcert`, installed via opam) and are
the same for both routes. `certirocq_compile_io_clight` (`theories/Compiler/compile_io_correct.v`)
states that every behaviour of the generated Clight program `pc` (`Clight.semantics2`) on the
input `print_value p a` terminates with exit code 0 after printing exactly `print_value p v`
(`f a` evaluates to `v`), or runs out of memory. `certirocq_compile_io_correct`
states the same for `tp`, where `transf_clight2_program pc = OK tp` (CompCert's verified
backend, down to Asm); it is derived from the Clight theorem with CompCert's
`transf_clight2_program_preservation`. The `_total` variants drop the hypothesis that `f a`
evaluates. All assume that
the runtime (`runtime/gc_stack.c`, `runtime/certirocq_io.c`) meets `runtime_input_spec`
(`theories/Codegen/Harness_input.v`: the GC, `getchar` and `putchar` behave as specified).

1. **Default build (C route).** `dune build`. The plugin prints `pc` as C and compiles it
   with a C compiler: `$CERTIROCQ_CC` if set, else `ccomp` if it is on the `PATH`, else `cc`
   (extra flags in `$CERTIROCQ_CFLAGS`; with `ccomp` the plugin passes `-fnone`). No CompCert
   OCaml code is compiled into the plugin. Trusted, besides the theorem's assumptions: the C
   printer (`plugins/plugin/static/printCsyntax.ml`), the C compiler (for `ccomp`: its parser
   and elaboration to Clight, `Asmexpand`, `PrintAsm`; the rest is verified), the assembler
   and the linker.
2. **Optional build (verified backend).** `git submodule update --init submodules/CompCert`,
   then `COMPCERT_BACKEND=1 dune build`. The plugin is then the library of
   `plugins/plugin_compcert`: its extraction also contains `transf_clight2_program`
   (`plugins/compcert_gen/directives.v`), and it compiles CompCert's hand-written OCaml
   (register allocation, `Asmexpand`, `PrintAsm`, ...), copied unmodified from the submodule
   (`plugins/compcert_gen/compcert.inc`). The backend is the one of the architecture of the
   installed `coq-compcert`: x86-64 Linux, AArch64 Linux or AArch64 macOS (the directives
   of `plugins/compcert_gen/directives_<arch>.v`, and `configuration.sh`). The build fails if
   the submodule is missing, if its version differs from the installed `coq-compcert` or from
   `ccomp -version`, or if `coq-compcert` has another target (`plugins/compcert_gen/check.sh`). Building again without `COMPCERT_BACKEND=1` switches
   back to the default plugin. `CompileIO` then emits the Asm program `tp` and assembles it (option
   `--c-backend` selects the C route). Trusted: CompCert's `Asmexpand` and `PrintAsm`, the
   assembler and the linker.

CompCert is not part of this repository: it is referenced as a git submodule
(`submodules/CompCert`, pinned to the release matching the supported `coq-compcert`). The
default build compiles CertiRocq code and the OCaml extracted from the parts of CompCert's
Rocq development that CertiRocq already used (Clight syntax, `Ctypes`, `AST`, `Integers`,
`Maps`, ...; in CompCert these files are dual-licensed under the INRIA Non-Commercial License
Agreement and the GNU LGPL, the Flocq files under the LGPL). The printers and conversions in
`plugins/*/static/{printCsyntax,printClight,printAST,camlrocq}.ml` were adapted from CompCert
and keep its headers (INRIA Non-Commercial and LGPL 2.1+, resp. GPL 2+ for `camlrocq.ml`).
Building the optional route compiles further CompCert code (most of it under
the INRIA Non-Commercial License Agreement, some files dual-licensed under it and the GNU
LGPL), and the resulting plugin is subject to CompCert's license terms, see
`submodules/CompCert/LICENSE`. This is a factual note, not legal advice.

## Directory structure

* `libraries/` contains shared Rocq utilities used throughout the development
* `theories/` contains the core compiler development and proofs
* `plugins/` contains the Rocq plugins, with `plugins/plugin/` as the main plugin and `plugins/cplugin/` as the vanilla-extraction variant used as the more conservative plugin variant and as the basis for the bootstrapped tools
* `runtime/` contains the C runtime support and FFI helpers used by generated programs
* `tests/` contains demos, regression tests, and end-to-end test harnesses
* `bootstrap/` contains the bootstrapped CertiRocq plugin for Rocq and
  a CertiRocq-compiled variant of MetaRocq's safe type checker

Structure of the theories directory:

* `theories/common`: contains common utilities shared across the development
* `theories/LambdaBox_to_LambdaANF`: contains the translation from MetaRocq's erased LambdaBox language to CertiRocq's ANF IR
* `theories/LambdaANF`: contains the λANF IR, optimization pipeline, and proofs
* `theories/Compiler`: contains the top-level CertiRocq pipeline
* `theories/Codegen`: contains the Clight code generator
* `theories/CodegenWasm`: contains the Wasm code generator
* `theories/Glue`: contains glue-code generation support
* `theories/Extraction` and `theories/ExtractionVanilla`: contain the extraction entry points used to build the two plugin variants

## Acknowledgements

[Formal Vindications](https://formalv.com) has been supporting the development of the CertiRocq compiler since 2025.

## Bugs 

We use github's [issue tracker](https://github.com/CertiRocq/certirocq/issues) to keep track of bugs and feature requests.
