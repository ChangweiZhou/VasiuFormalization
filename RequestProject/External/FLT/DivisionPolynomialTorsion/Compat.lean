/-
Mathlib 4.28 compatibility for the pinned Anthropic FLT EDS port.
Adapted 2026-10-08 from Definitions/Def_Compat_Mathlib430.lean, Block E,
commit 6e837e75355538c7f80bab5b956861e86c4eacc2 (Apache-2.0).
Modification: alias existing 4.28 predicates and lemmas instead of copying
the later compatibility definitions or unrelated representation-theory APIs.
See LICENSE, NOTICE, and ATTRIBUTION.md in this directory.
-/
import Mathlib.NumberTheory.EllipticDivisibilitySequence

universe u
variable {R : Type u} [CommRing R]

abbrev IsEllSequence' (W : ℤ → R) : Prop := IsEllSequence W
abbrev IsDivSequence' (W : ℤ → R) : Prop := IsDivSequence W
abbrev IsEllDivSequence' (W : ℤ → R) : Prop := IsEllDivSequence W

lemma isEllSequence'_id : IsEllSequence' id := isEllSequence_id
lemma isDivSequence'_id : IsDivSequence' id := isDivSequence_id
theorem isEllDivSequence'_id : IsEllDivSequence' id := isEllDivSequence_id

variable {W : ℤ → R}
lemma IsEllSequence'.smul (h : IsEllSequence' W) (x : R) : IsEllSequence' (x • W) :=
  IsEllSequence.smul h x
lemma IsDivSequence'.smul (h : IsDivSequence' W) (x : R) : IsDivSequence' (x • W) :=
  IsDivSequence.smul h x
lemma IsEllDivSequence'.smul (h : IsEllDivSequence' W) (x : R) : IsEllDivSequence' (x • W) :=
  IsEllDivSequence.smul h x
