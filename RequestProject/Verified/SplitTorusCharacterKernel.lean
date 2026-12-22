import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The character-lattice finite-kernel argument in Vasiu Lemma 3.1.6

This file formalizes the elementary lattice core of the first half of Vasiu's
Lemma 3.1.6.  For a map of finite free character lattices, full rank over the
rationals says exactly that every target character acquires an integral
multiple lying in the image.  The cokernel is therefore a finitely generated
torsion abelian group, hence finite.
-/

namespace VasiuICM

universe uX uY

/-- **Character-lattice map in Vasiu Lemma 3.1.6.**  This packages the
contravariant additive map between finite-rank free integral character
lattices.  `AddGroup.FG` is the finite-generation consequence needed by the
finite-cokernel argument; freeness is recorded explicitly as source data. -/
structure SplitTorusCharacterMap where
  source : Type uX
  target : Type uY
  sourceAddCommGroup : AddCommGroup source
  targetAddCommGroup : AddCommGroup target
  sourceFG : AddGroup.FG source
  targetFG : AddGroup.FG target
  sourceIsFreeAbelian : Module.Free ℤ source
  targetIsFreeAbelian : Module.Free ℤ target
  map : source →+ target

namespace SplitTorusCharacterMap

attribute [instance] sourceAddCommGroup targetAddCommGroup sourceFG targetFG
  sourceIsFreeAbelian targetIsFreeAbelian

/-- **Rational full-rank condition in the split-torus step of Vasiu Lemma
3.1.6.**  This is the denominator-clearing integral formulation of
surjectivity after tensoring the character map with `ℚ`: every target
character has a nonzero positive integral multiple in the image. -/
def RationallyFullRank (F : SplitTorusCharacterMap) : Prop :=
  ∀ y : F.target, ∃ n : ℕ, 0 < n ∧ n • y ∈ F.map.range

/-- **Character cokernel in Vasiu Lemma 3.1.6.**  For a contravariant map of
split tori, this quotient controls the diagonalizable kernel. -/
abbrev characterCokernel (F : SplitTorusCharacterMap) := F.target ⧸ F.map.range

/-- **Full rational rank makes the integral character cokernel torsion in
Vasiu Lemma 3.1.6.** -/
theorem characterCokernel_isTorsion (F : SplitTorusCharacterMap)
    (hfull : F.RationallyFullRank) : AddMonoid.IsTorsion F.characterCokernel := by
  intro q
  refine Quotient.inductionOn' q ?_
  intro y
  obtain ⟨n, hn, hy⟩ := hfull y
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨n, hn, ?_⟩
  change (↑(n • y) : F.characterCokernel) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr hy

/-- **Finite character cokernel in Vasiu Lemma 3.1.6.**  A finite-rank free
integral character lattice has finitely generated additive group; its
full-rank quotient is torsion by `characterCokernel_isTorsion`, hence finite. -/
theorem finite_characterCokernel_of_rationallyFullRank
    (F : SplitTorusCharacterMap) (hfull : F.RationallyFullRank) :
    Finite F.characterCokernel := by
  apply AddCommGroup.finite_of_fg_torsion
  exact F.characterCokernel_isTorsion hfull

/-- **Standard character/kernel translation used in Vasiu Lemma 3.1.6.**
Mathlib does not currently provide affine diagonalizable group schemes.  This
is the single external interface at that boundary.  Its predicate is indexed
by the actual character map, and its only theorem says that a finite character
cokernel represents a finite flat diagonalizable kernel. -/
structure DiagonalizableKernelTheorem where
  -- Lean 4.31 no longer turns free universes of fields into structure
  -- universe parameters, so name them to keep the interface universe-polymorphic.
  HasFiniteFlatKernel : SplitTorusCharacterMap.{uX, uY} → Prop
  finiteFlat_of_finiteCokernel : ∀ F : SplitTorusCharacterMap.{uX, uY},
    Finite F.characterCokernel → HasFiniteFlatKernel F

/-- **Split-torus finite-kernel conclusion in Vasiu Lemma 3.1.6.**  Rational
full rank gives a finite character cokernel internally, and the one standard
diagonalizable-group theorem translates it to finite flatness. -/
theorem finiteFlatDiagonalizableKernel_of_rationallyFullRank
    (H : DiagonalizableKernelTheorem) (F : SplitTorusCharacterMap)
    (hfull : F.RationallyFullRank) : H.HasFiniteFlatKernel F :=
  H.finiteFlat_of_finiteCokernel F
    (F.finite_characterCokernel_of_rationallyFullRank hfull)

end SplitTorusCharacterMap
end VasiuICM

#print axioms VasiuICM.SplitTorusCharacterMap.characterCokernel_isTorsion
#print axioms VasiuICM.SplitTorusCharacterMap.finite_characterCokernel_of_rationallyFullRank
#print axioms VasiuICM.SplitTorusCharacterMap.finiteFlatDiagonalizableKernel_of_rationallyFullRank
