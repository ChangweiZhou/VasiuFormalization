import RequestProject.Vasiu.StandardModularReflexPrimeQuotient
import RequestProject.Vasiu.StandardModularResidualDeckQuotient
import RequestProject.Vasiu.StandardModularIntegralLevelThreeModel
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# The actual finite etale cover of the fixed quotient

The explicit basis 1,C makes the cover finitely presented over the invariants.
Combined with its proved fpqc torsor this removes the finite-presentation
hypothesis from the actual etaleness theorem. The actual fixed-ring projection
is finite, etale and surjective. The cover is smooth over the reflex prime,
and surjectivity of the fixed quotient over that base follows from the exact
factorization. Quotient smoothness still requires a separate proof; no
source-smoothness descent premise or extension property is introduced here.
-/

noncomputable section
namespace VasiuICM.StandardModularTargetHodgeOrbit
open AlgebraicGeometry CategoryTheory
open StandardModularIntegralLevelThree StandardModularIntegralAdjointQuotient
open StandardModularIntegralDeckQuotient StandardModularResidualDeckQuotient
open StandardModularIntegralAdjointBaseChange ModularCurveLiteralSemantics
open FiniteGroupQuotient

attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction
attribute [local instance] StandardModularIntegralAdjointQuotient.affineSelfModule

/-- The actual finite free basis supplies module, hence algebra, finite
presentation over the invariants; no Noetherian hypothesis is needed. -/
theorem deck_finitePresentation (R : Type) [CommRing R] (h2 : IsUnit (2 : R)) :
    Algebra.FinitePresentation (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) := by
  haveI := deckFree R h2
  haveI := moduleFinite_invariant R h2
  haveI : Module.FinitePresentation
      (invariantSubalgebra R (CoordinateRing R) DeckGroup) (CoordinateRing R) :=
    Module.finitePresentation_of_projective _ _
  infer_instance

/-- The exact invariant-algebra quotient projection is actually etale. -/
theorem fixedProjection_etale (R : Type) [CommRing R] (h2 : IsUnit (2 : R))
    [Nontrivial (CoordinateRing R)] : Etale (quotientProjection R) := by
  haveI := deck_finitePresentation R h2
  haveI : Etale (deckQuotientProj R) :=
    etale_quotientProj_of_fpqc R (CoordinateRing R) DeckGroup (isFpqcFreeQuotientAction R h2)
  have h : Etale (deckQuotientProj R ≫ (invariantQuotientIsoFixed R).hom) := inferInstance
  rw [deckQuotientProj_invariantQuotientIsoFixed] at h
  exact h

/-- The same projection is finite, through the same actual fixed-ring map. -/
theorem fixedProjection_isFinite (R : Type) [CommRing R] (h2 : IsUnit (2 : R)) :
    IsFinite (quotientProjection R) := by
  haveI := isFinite_deckQuotientProj R h2
  have h : IsFinite (deckQuotientProj R ≫ (invariantQuotientIsoFixed R).hom) := inferInstance
  rw [deckQuotientProj_invariantQuotientIsoFixed] at h
  exact h

/-- The same projection is a surjective etale cover, not just a finite map. -/
theorem fixedProjection_surjective (R : Type) [CommRing R] (h2 : IsUnit (2 : R))
    [Nontrivial (CoordinateRing R)] : Surjective (quotientProjection R) := by
  haveI := surjective_deckQuotientProj R h2
  have h : Surjective (deckQuotientProj R ≫ (invariantQuotientIsoFixed R).hom) := inferInstance
  rw [deckQuotientProj_invariantQuotientIsoFixed] at h
  exact h

/-- The actual cover remains smooth after its proved arithmetic base isomorphism. -/
theorem reflexCoverStructure_smooth (p : ℕ) (hp : p.Prime) :
    Smooth (reflexCoverStructure p hp) := by
  haveI : Smooth (coverStructure (IntLocalizedAt p hp)) :=
    StandardModularIntegralLevelThreeModel.smooth_structureMorphism _
  unfold reflexCoverStructure
  infer_instance

/-- The fixed quotient is surjective over the original reflex-prime base,
by the smooth cover's actual nonempty fibres and the exact projection factorization. -/
theorem reflexFixedIntegralModel_surjective (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Surjective (reflexFixedIntegralModel p hp).structureMorphism := by
  have h3 : IsUnit (3 : IntLocalizedAt p hp) := by
    have hm : (3 : ℤ) ∈ intPrimeCompl p hp := by
      rw [mem_intPrimeCompl_iff hp]
      intro hd
      have hd' : p ∣ 3 := by exact_mod_cast hd
      have hle := Nat.le_of_dvd (by decide : 0 < 3) hd'
      omega
    simpa using! IsLocalization.map_units (IntLocalizedAt p hp)
      (⟨3, hm⟩ : intPrimeCompl p hp)
  haveI : Surjective (coverStructure (IntLocalizedAt p hp)) :=
    StandardModularIntegralLevelThreeModel.surjective_structureMorphism _ h3
  haveI : Surjective (reflexCoverStructure p hp) := by
    unfold reflexCoverStructure
    infer_instance
  haveI : Surjective (quotientProjection (IntLocalizedAt p hp) ≫
      (reflexFixedIntegralModel p hp).structureMorphism) := by
    rw [reflexQuotientProjection_over]
    infer_instance
  exact Surjective.of_comp (quotientProjection (IntLocalizedAt p hp)) _

/-- The integral model at the actual reflex prime has the actual finite,
etale, surjective residual projection as a cover. -/
theorem reflexFixedQuotientProjection_finite_etale_surjective
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsFinite (quotientProjection (IntLocalizedAt p hp)) ∧
      Etale (quotientProjection (IntLocalizedAt p hp)) ∧
      Surjective (quotientProjection (IntLocalizedAt p hp)) := by
  letI := arithmeticCoordinateRing_nontrivial p hp
  exact ⟨fixedProjection_isFinite _ (isUnit_two_intLocalizedAt p hp hp5),
    fixedProjection_etale _ (isUnit_two_intLocalizedAt p hp hp5),
    fixedProjection_surjective _ (isUnit_two_intLocalizedAt p hp hp5)⟩

end VasiuICM.StandardModularTargetHodgeOrbit

#print axioms VasiuICM.StandardModularTargetHodgeOrbit.deck_finitePresentation
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexCoverStructure_smooth
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexFixedIntegralModel_surjective
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexFixedQuotientProjection_finite_etale_surjective
