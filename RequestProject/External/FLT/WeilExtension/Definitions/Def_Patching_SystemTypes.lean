/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Definitions/Def_Patching_SystemTypes.lean`,
under Apache-2.0 (Copyright 2026 Anthropic, PBC).
See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: only the definition `Module.depth` is extracted (verbatim); the patching
classes and the `Algebra.TopologicallyFG` instance of the upstream file are not needed by the
Weil-extension closure and are omitted.
-/
import Mathlib

set_option autoImplicit false

open IsLocalRing

open RingTheory in

/-- The depth of a module over a local ring: the supremum of the lengths of weakly regular
sequences in the maximal ideal. -/
noncomputable def Module.depth (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] : ℕ∞ :=
  sSup { List.length s | (s : List R)
    (_ : Sequence.IsWeaklyRegular M s)
    (_ : ∀ r ∈ s, r ∈ maximalIdeal R) }
