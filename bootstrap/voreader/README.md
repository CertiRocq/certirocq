# The .vo reader

The reader of Rocq's .vo files and its translation to MetaRocq, compiled to C by
CertiRocq, and vochk, which checks the translated libraries with MetaRocq's safe
checker. The directory holds:
- `theories/`: the theory `CertiRocq.VoReader` (package `rocq-voreader`), with the
  correctness proofs; it only depends on MetaRocq;
- `programs/`: the programs, Rocq libraries that the scripts compile to C (in
  `build/`) with `certirocq emit` (`bootstrap/certirocq`), the command that runs the
  bootstrapped compiler;
- `plugin/`: the verified quoter of the `certirocq` command (`--quoting verified`),
  the reader as a plugin (package `rocq-voreader-plugin`);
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

- `voreader.v`: the reader, a Rocq program that prints the lines of the report
  of its arguments (`theories/Reports.v`). `voreader_ffi.c` implements its I/O
  primitives: reading a file and the command-line arguments, and printing.
- `build_voreader.sh` compiles `voreader.main` to C (`build/voreader.main.c`)
  with `certirocq emit -O 2`. At that level its loops run in constant stack
  space.
- `theories/Hashes.v`: the hashes of the decoded opaque proofs and library;
  `theories/AstHash.v`: the hashes of MetaRocq's declarations, which the reader and
  the reference both print.
- `build_voreader.sh` builds `build/voreader`, which `run.sh` tests.

It has four commands:

- `build/voreader FILE.vo [-h | -v]` reads the file through every layer of
  `bootstrap/voreader/theories` and prints:
  - for each segment, its number of objects, a digest of its heap, and the
    schemas it is valid for (parsing, `Marshal.v`, and validation,
    `Schema.v`);
  - the failures to decode the opaque proofs and the library (`Decode.v`);
  - with `-h`, a hash of the decoded opaque proofs and a hash of the decoded
    library, to compare with Rocq's kernel (`ref/refterms.ml`); with `-v`, also
    the hash of each proof and of each field of the library.
- `build/voreader -t A.vo ... Z.vo` translates the libraries to MetaRocq in
  this order, each one in the environment of the ones before it
  (`Library.v`). It prints a line for each declaration of the last one:
  its name and three hashes (`AstHash.v`): of the declaration, of the
  declaration without the universe instances of inductive types, and of the
  declaration without the names of binders.
- `build/voreader -d FILE.vo` prints the logical names of the direct
  dependencies of the library.
- `build/voreader -w FILE.vo` writes the file back from the values that the
  reader parses (`VoWrite.v`), and prints, for each segment and then for the
  whole file, whether the bytes written are identical to the file's, or the
  first byte where they differ. With `-o OUT`, it writes them to the file `OUT`
  instead, to compare with `cmp FILE.vo OUT`: the comparison then does not rely
  on the reader's own (`VoWrite.first_diff`).

The `certirocq` command gives the same reports, with the reader of its plugin
(`plugin/`, verified mode), in `certirocq check vo [-Q ...] FILE.vo`, with
`--hashes` (`-h`), `--all-hashes` (`-v`), `--translate` (`-t`), `--deps` (`-d`)
or `--rewrite` (`-w`), and `--rewrite -o OUT`, after which it runs
`cmp FILE.vo OUT`. It fails when a file cannot be read, parsed or decoded, or
is not written back as it is.

### The writer

The writer of marshalled values (`MarshalWrite.v`) writes each object at its
first occurrence, in preorder, with the shortest encoding of each token, as
OCaml's `Marshal` does. It is proved to write a marshalling of every value
that has one (`MarshalWriteCorrect.write_encodes`). With the soundness and the
completeness of the parser, the round trip: what the parser reads, the writer
writes back, no longer, and the parser reads it back
(`MarshalWriteCorrect.parse_write`). The writer of .vo files (`VoWrite.v`) lays
out the segments and their summary as Rocq's `lib/objFile.ml`, with the digests
given: `read_vo` reads back the summary and the bytes of each segment
(`VoWriteCorrect.read_write_vo`).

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

## The verified quoter

With `--quoting verified`, the `certirocq` command (`bootstrap/certirocq`) reads the
definitions that it compiles, evaluates or checks with the reader, in place of
MetaRocq's quotation of Rocq's environment:

```sh
certirocq eval --quoting verified [-Q ...] LIB.vo NAME
certirocq check --quoting verified [-Q ...] LIB.vo
```

The command loads the plugin `rocq-voreader-plugin.plugin` (`plugin/`), which
registers the quoter in the vanilla plugin. The quotation of a constant or of an
inductive type is a MetaRocq program: the term that refers to it, in the
environment of its library and of the dependencies of that library, which the
reader reads from their .vo files (`Libraries.v`): it finds them in Rocq's load
path and reads each one after its own dependencies. The constants that are
implemented in C lose their bodies, as with MetaRocq's quotation
(`Pipeline_utils.strip_prim_bodies`).

The program is a raw one (`runtime/certirocq_raw.h`): it stays in the heap of the
compiled reader, which an OCaml custom block holds, and the bootstrapped compiler or
checker reads it from there, as it is, without copying it to the OCaml heap nor
changing its representation (the compiled programs represent it in the same way).
Only the OCaml code that reads programs (the vanilla compiler, the glue code) gets a
copy of it (`Plugin_utils.ml_program`).

As this environment is the whole of the library and of its dependencies, `certirocq
check --quoting verified` checks what rocqchk checks; with `--scope library`, only the
declarations of the library are checked, the others trusted, as Rocq's kernel does
when it compiles the library (and rocqchk -norec). MetaRocq's quotation only gives the
declarations that the library needs, and `--scope all` refuses it. The check goes on
after a declaration that does not typecheck, without it, and reports all of them.

- `theories/Libraries.v`: reading a .vo file, finding the file of a library in a
  load path, and the environment of a library and of its dependencies, given the
  function that reads files.
- `plugin/Quote.v`: `quote prims lp dp r`, the program of the reference `r` (built
  from the names of the environment, so that it does not point to the OCaml
  arguments) in the environment of the library `dp` in the load path `lp`, without
  the bodies of the constants `prims`. The dune rule compiles it to C with
  `certirocq emit`.
- `plugin/voreader_stubs.c`: runs it and gives its result as a raw program, whose
  heap the finalizer of the custom block frees; it also copies raw programs to the
  OCaml heap, keeping their sharing. The C code of the plugin has hidden
  visibility: the plugins of the bootstrapped compiler and checker define the same
  symbols.
- `plugin/voreader_plugin.ml`: passes the primitives, Rocq's load path, the library
  of the definition and the definition, and registers the copy of raw programs,
  whose representation it maps back to that of MetaRocq's quotation
  (`Certirocq.unfix_program`, the inverse of the mapping that the bootstrapped
  compiler applies to its input). With `VOREADER_COPY=1`, the quoter gives that
  copy instead of the raw program, to compare them.

The verified quotation only quotes constants and inductive types (not the terms with
which `--allow-unverified-remappings` binds the constants of remapped inductive types),
from compiled libraries. As Rocq's `Evd.fresh_global` does for MetaRocq's quotation, it
gives a universe polymorphic one an instance of fresh levels, which it declares in the
universes of the program with the constraints of the definition on them
(`plugin/Quote.v`). As it reads all
the dependencies of the library, `check` checks the whole environment of the
library and of its dependencies at once. Reading takes about 70 ms per library:
5 s for the 87 libraries that `tests/cli/Programs.v` needs. `plugin/test.sh`
compares its results with those of MetaRocq's quotation.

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
