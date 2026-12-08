(** The constants that CertiRocq inlines in λ□ in every program, before
    compiling it: loaded with the plugin.

    - [andb], [orb] and MetaRocq's [compare_cont] are functions. Called, they
      get both arguments evaluated, so [b && f x] computes [f x] even when [b]
      is [false], and [compare_cont c d] (with which MetaRocq's comparisons
      combine those of their components) computes [d] even when [c] decides
      the result. Inlined, the β-reductions of erasure leave a match, and the
      second argument is computed only when needed, as with OCaml's [&&]. *)
From CertiRocq.VanillaPlugin Require Import Loader.
From MetaRocq.Utils Require MRCompare.

CertiRocq Extract Inline [ andb, orb, MetaRocq.Utils.MRCompare.compare_cont ].
