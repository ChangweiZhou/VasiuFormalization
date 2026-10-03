import RequestProject.Vasiu.StandardModularResidualDeckQuotient
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Finite étaleness of the actual residual deck quotient

The proved basis `1,C` makes the cover finitely presented over its invariant
ring. This removes the finite-presentation premise from the previous torsor
étaleness theorem. The resulting finite, étale, surjective projection is the
same fixed-ring projection used by the actual generic-fibre comparison.

This is the concrete finite residual quotient required by the framework of
Va3 §3.4.5. Its adelic level assignment still requires the marked-action
comparison; no finite-level extension property or final transfer is asserted.
-/

noncomputable section
namespace VasiuICM.StandardModularResidualDeckQuotient

open AlgebraicGeometry CategoryTheory
open StandardModularIntegralLevelThree StandardModularIntegralAdjointQuotient
open StandardModularIntegralDeckQuotient StandardModularIntegralAdjointBaseChange
open FiniteGroupQuotient

attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction
attribute [local instance] StandardModularIntegralAdjointQuotient.affineSelfModule

variable (R : Type) [CommRing R] (h2 : IsUnit (2 : R))

include h2 in
/-- The actual rank-two basis proves finite presentation over the invariants. -/
theorem finitePresentation_deck :
    Algebra.FinitePresentation (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) := by
  letI := deckFree R h2
  letI := moduleFinite_invariant R h2
  letI : Module.FinitePresentation
      (invariantSubalgebra R (CoordinateRing R) DeckGroup) (CoordinateRing R) :=
    Module.finitePresentation_of_projective _ _
  exact Algebra.FinitePresentation.of_finitePresentation _ _

include h2 in
/-- The actual fixed-ring projection is finite, étale, and surjective. -/
theorem finiteEtaleSurjective_fixedProjection [Nontrivial (CoordinateRing R)] :
    IsFinite (quotientProjection R) ∧ Etale (quotientProjection R) ∧
      Surjective (quotientProjection R) := by
  letI := finitePresentation_deck R h2
  letI := isFinite_deckQuotientProj R h2
  letI : Etale (deckQuotientProj R) :=
    etale_quotientProj_of_fpqc R (CoordinateRing R) DeckGroup
      (isFpqcFreeQuotientAction R h2)
  letI := surjective_deckQuotientProj R h2
  rw [← deckQuotientProj_invariantQuotientIsoFixed R]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- At every prime `p ≥ 5`, the actual arithmetic residual quotient has a
finite étale surjective projection, with no finite-presentation input. -/
theorem arithmeticFixedQuotient_finiteEtaleSurjective
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsFinite (arithmeticFixedQuotient p hp hp5).proj ∧
      Etale (arithmeticFixedQuotient p hp hp5).proj ∧
      Surjective (arithmeticFixedQuotient p hp hp5).proj := by
  letI := arithmeticCoordinateRing_nontrivial p hp
  exact finiteEtaleSurjective_fixedProjection (IntLocalizedAt p hp)
    (isUnit_two_intLocalizedAt p hp hp5)

end VasiuICM.StandardModularResidualDeckQuotient

#print axioms VasiuICM.StandardModularResidualDeckQuotient.finitePresentation_deck
#print axioms VasiuICM.StandardModularResidualDeckQuotient.finiteEtaleSurjective_fixedProjection
#print axioms VasiuICM.StandardModularResidualDeckQuotient.arithmeticFixedQuotient_finiteEtaleSurjective
