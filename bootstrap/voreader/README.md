# The .vo reader

The reader of Rocq's .vo files and its translation to MetaRocq, compiled to C by
CertiRocq, and vochk, which checks the translated libraries with MetaRocq's safe
checker. The directory holds:
- `theories/`: the theory `CertiRocq.VoReader` (package `rocq-voreader`), with the
  correctness proofs; it only depends on MetaRocq;
- `programs/`: the programs, Rocq libraries that the scripts compile to C (in
  `build/`) with `certirocq emit` (`bootstrap/certirocq`), the command that runs the
  bootstrapped compiler;
- `runtime/`: their C code: the I/O primitives (`voreader_ffi.c`), the arithmetic of
  the fast modes (`remap_int.h`) and the `main` functions;
- `build_voreader.sh`, `build_vochk.sh`, `run.sh`: the builds and the tests, run from
  this directory or with its path.

The reader is compared with Rocq, which reads the same files, and with MetaRocq,
which quotes the libraries they contain.

```sh
make voreader-deps                          # this checkout's build, without its proofs
bootstrap/voreader/run.sh $(find "$(rocq c -where)" -name '*.vo')
```

`make voreader-deps`, the alias `deps` of `bootstrap/voreader/dune`, builds what
the scripts of this directory load, without the correctness proofs: the
theories of the reader, the plugins, the bootstrapped compiler, which they
read from the build directory, and the `certirocq` command.

`run.sh` builds the reader and runs two comparisons. It fails if either one
finds a difference.

## The reader

- `voreader.v`: the reader, a Rocq program that prints what it reads.
  `voreader_ffi.c` implements its I/O primitives: reading a file and the
  command-line arguments, and printing.
- `build_voreader.sh` compiles `voreader.main` to C (`build/voreader.main.c`)
  with `certirocq emit -O 2`. At that level its loops run in constant stack
  space.
- `asthash.v`: the hashes of MetaRocq's declarations, which the reader and
  the reference both print.
- `build_voreader.sh` builds `build/voreader`, which `run.sh` tests.

It has three commands:

- `build/voreader FILE.vo [-v]` reads the file through every layer of
  `bootstrap/voreader/theories` and prints:
  - for each segment, its number of objects, a digest of its heap, and the
    schemas it is valid for (parsing, `Marshal.v`, and validation,
    `Schema.v`);
  - a hash of the decoded opaque proofs and a hash of the decoded library
    (`Decode.v`). With `-v`, also the hash of each proof and of each field
    of the library.
- `build/voreader -t A.vo ... Z.vo` translates the libraries to MetaRocq in
  this order, each one in the environment of the ones before it
  (`Library.v`). It prints a line for each declaration of the last one:
  its name and three hashes (asthash.v): of the declaration, of the
  declaration without the universe instances of inductive types, and of the
  declaration without the names of binders.
- `build/voreader -d FILE.vo` prints the logical names of the direct
  dependencies of the library.

The decoding of terms recurses as deep as the terms go (up to 33000 in Rocq,
Stdlib, MetaRocq, CompCert, ...). The reader needs a large stack:
`ulimit -s 65520`.

`build/voreader` holds the reader compiled in two modes, which `--mode M`
chooses (`voreader_main.c`):

- `verified` (the default): `voreader.main`, with the verified pipeline;
- `fast`: `voreader.main` compiled where `remap_nat.v` is imported, where `nat`, `positive`, `N` and `Z` are
  represented by primitive integers (`remap_nat.v`, `remap_int.v`). The
  remapping is not verified.

The symbols of each compiled reader are prefixed with its name
(`voreader_fast_body`, ...), so that the two can be linked together.

## vochk

`build_vochk.sh` builds `build/vochk`, which checks the libraries of .vo files
with MetaRocq's safe checker (`vochk.v`):

```sh
bootstrap/voreader/build_vochk.sh
bootstrap/voreader/build/vochk [-j N] [--mode M] [--assume] [FLAGS] A.vo ... Z.vo
```

It has the same two modes: `verified` (`vochk.v`) and `fast` (`vochk.v`
compiled where `vochk_fast.v` is imported), which also unboxes the small universe levels of MetaRocq's loop checking
(`IntLevels.Small`). With `--assume`, only the
declarations of the last library are checked. With `-j N`, `N` workers check
them in parallel.

The flags of the checker (`config.checker_flags`) are Rocq's by default, and these
options change them:
- `--eta`: the eta rules for functions and primitive records, as `MetaRocq
  UnsafeCheck`. They are not verified, but Rocq's libraries need them: without
  them, the check fails on `Corelib.Init.Logic.ex_rect`.
- `--no-check-univs`: the universe constraints are not checked.
- `--no-prop-sub-type`: `Prop` is not a subtype of `Type`.
- `--indices-matter`: the sorts of the indices count in those of the inductive
  types.

## Comparison with Rocq, on the .vo files given

For each file given, the output of `build/voreader FILE.vo` must be the same as:

- `ref/refdigest.ml`: the same digests and validity, computed with Rocq's
  own parser and validator (`checker/analyze.ml`, `validate.ml`,
  `values.ml`). They are taken from the git checkout `$ROCQ_SRC` (default
  `../rocq`, next to this checkout), at revision `$ROCQ_REV` (default
  `V9.1.1`, the version whose .vo files the reader reads).
- `ref/refterms.ml`: the same hashes of the opaque proofs and of the
  library, computed on the values that Rocq's kernel reads. It must be
  built against the kernel of that version of Rocq, so its OCaml libraries
  generally belong to another opam switch. Set `$REF_ENV` to a script that
  sets `PATH` and `OCAMLPATH` for an `ocamlfind` that has
  `rocq-runtime.kernel`. Without `$REF_ENV`, the hashes of the decoded
  values are not compared.

All 1667 .vo files of Rocq, Stdlib, MetaRocq, CompCert, Flocq, ... agree.

## Comparison with MetaRocq, on the libraries `$METAROCQ_LIBS`

For each library in `$METAROCQ_LIBS` (logical names; default
`Corelib.Init.Logic Corelib.Init.Specif Corelib.Classes.CMorphisms`; empty
to skip):

1. `ref/quoteref.sh LIB` requires the library in Rocq and quotes each of
   its declarations with MetaRocq: `tmQuoteConstant` and
   `tmQuoteInductive`. It prints the same lines as `voreader -t`.
2. `run.sh` finds the library's dependencies with `voreader -d` and their
   files with `Locate Library`. It sorts them so that dependencies come
   first, then runs `voreader -t` on them.
3. Each declaration must have the same hash on both sides. Declarations
   that differ only in the names of binders are reported but are not
   failures. Any other difference fails: a declaration missing on one side,
   or one that differs beyond the names of binders.

Files go to `build/quoteref/`: `LIB.ref` (MetaRocq), `LIB.out` (the reader)
and `LIB.diff` (the differences).

What is compared, and why:

- Only declarations whose name is canonical are compared. Rocq's
  environment also holds copies under other names: declarations copied by
  `Include`, and aliases. MetaRocq's terms refer to canonical names only,
  so the translation leaves those copies out, and so does
  `quoteref.sh` (by `tmLocate`).
- The names of binders can differ for the eta-expansions of partial
  applications of template polymorphic inductive types, such as `cons`.
  MetaRocq's quoter takes those names from the type that Rocq's retyping
  infers. Rocq renames that type with `Arguments`, which is not part of the
  kernel's values. The terms are the same up to the names of binders.
- `tmQuoteConstant` fails on primitive constants (`PrimInt63`,
  `PrimFloat`, ...), so libraries that declare them cannot be compared.

Quoting and translating a large library takes minutes. For
`Stdlib.Arith.PeanoNat`, about 2 minutes to quote and 4 to translate (with
its dependencies). To also check some Stdlib libraries:

```sh
METAROCQ_LIBS="Stdlib.Arith.PeanoNat Stdlib.Lists.List" bootstrap/voreader/run.sh
```

Results:

- Corelib.Init.Logic, Corelib.Init.Datatypes, Corelib.Classes.CMorphisms,
  Corelib.Classes.RelationClasses and Stdlib.Arith.PeanoNat agree fully.
- Corelib.Init.Specif and Stdlib.Lists.List agree up to the names of
  binders: 1 and 29 declarations differ in them.

## Schemas

`schema/genschema.sh` regenerates `bootstrap/voreader/theories/Schemas.v` from Rocq's
`checker/values.ml`, at `$ROCQ_REV`.
