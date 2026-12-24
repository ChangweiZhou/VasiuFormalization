import RequestProject.Vasiu.StandardModularCyclotomicFixedBaseChange
import RequestProject.Foundations.ExtensionCotangentBaseChange
import RequestProject.Conditional.AllLevelCoverWithEP

-- Mathlib Dec 2026: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# Smooth finite-model geometry of the actual reflex-prime fixed quotient

The proved canonical cyclotomic multiplication isomorphism identifies the
actual finite etale deck cover with a genuine faithfully flat base change.
The cover is smooth over the cyclotomic base, so the already proved base
descent theorem gives smoothness of the actual fixed algebra. Surjectivity
and the exact generic-fibre comparison then supply IsSmoothIntegralModel.
This finite-model predicate includes no extension property. No identification
with an independently supplied canonical Shimura model is asserted.
-/

noncomputable section
namespace VasiuICM.StandardModularTargetHodgeOrbit
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
open StandardModularIntegralLevelThree StandardModularIntegralComponentBase
open StandardModularIntegralAdjointQuotient StandardModularIntegralAdjointBaseChange
open StandardModularIntegralDeckQuotient StandardModularCyclotomicFixedBaseChange
open ModularCurveLiteralSemantics FiniteGroupQuotient

attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction
attribute [local instance] StandardModularIntegralAdjointQuotient.affineSelfModule
attribute [local instance] StandardModularCyclotomicFixedBaseChange.cycAlgebra
attribute [local instance] StandardModularCyclotomicFixedBaseChange.cycScalarTower

/-- Smoothness of the cover over its actual finite etale cyclotomic base. -/
theorem smooth_cover_over_cyclotomic (R : Type) [CommRing R] (h3 : IsUnit (3 : R)) :
    Algebra.Smooth (Extension R) (CoordinateRing R) := by
  haveI := StandardModularIntegralComponentBase.etale R h3
  haveI := StandardModularIntegralLevelThreeSmooth.smooth_coordinateRing R
  exact
    { formallySmooth := Algebra.FormallySmooth.of_restrictScalars R (Extension R) (CoordinateRing R)
      finitePresentation :=
        Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R (Extension R) (CoordinateRing R) }

/-- The actual multiplication isomorphism supplies the genuine base-change
hypothesis for faithfully flat descent of smoothness. -/
theorem smooth_fixed_algebra (R : Type) [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    Algebra.Smooth R (adjointSubalgebra R) := by
  haveI := StandardModularIntegralComponentBase.faithfullyFlat R
  haveI := smooth_cover_over_cyclotomic R h3
  haveI : Algebra.Smooth (Extension R) (Extension R ⊗[R] Fixed R) :=
    Algebra.Smooth.of_equiv (invariantCyclotomicBaseChangeEquiv R h2).symm
  have hs : Algebra.Smooth R (Fixed R) :=
    FlatBaseChange.smooth_of_smooth_baseChange (R := R) (T := Extension R) (S := Fixed R)
  change Algebra.Smooth R (invariantSubalgebra R (CoordinateRing R) DeckGroup) at hs
  rw [invariantSubalgebra_eq_adjoint R] at hs
  exact hs

/-- The actual spectrum structure morphism of the invariant algebra is smooth. -/
theorem quotientStructure_smooth (R : Type) [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) : Smooth (quotientStructure R) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (smooth_fixed_algebra R h2 h3)

/-- Smoothness survives the proved arithmetic base isomorphism to the
original reflex-prime local ring. -/
theorem reflexFixedIntegralModel_smooth (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Smooth (reflexFixedIntegralModel p hp).structureMorphism := by
  haveI : Smooth (quotientStructure (IntLocalizedAt p hp)) :=
    quotientStructure_smooth _ (isUnit_two_intLocalizedAt p hp hp5) (integral_three_unit p hp hp5)
  change Smooth (quotientStructure (IntLocalizedAt p hp) ≫ reflexLocalBaseMap p hp)
  infer_instance

/-- The exact finite-level model is smooth and surjective over the original
reflex prime and has the proved generic identification over that base.
This is finite-model geometry, with no finite-level extension property. -/
theorem reflexFixedIntegralModel_isSmoothIntegralModel
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass (basePrime p hp).localRing) :
    ICMGeometry.IsSmoothIntegralModel
      (reflexFixedIntegralModel p hp).structureMorphism
      (enlargedFixedGenericObject (basePrime p hp) T).structureMorphism
      (reflexFixedGenericFibreIso p hp hp5 T) :=
  ⟨reflexFixedIntegralModel_smooth p hp hp5,
    reflexFixedIntegralModel_surjective p hp hp5,
    reflexFixedGenericFibreIso_over p hp hp5 T⟩

end VasiuICM.StandardModularTargetHodgeOrbit

#print axioms VasiuICM.StandardModularTargetHodgeOrbit.smooth_fixed_algebra
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexFixedIntegralModel_isSmoothIntegralModel
