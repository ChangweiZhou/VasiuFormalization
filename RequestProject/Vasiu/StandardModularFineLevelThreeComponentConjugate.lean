import RequestProject.Vasiu.StandardModularFineLevelThreeComponentCurve

/-!
Complex conjugation exchanges the two actual cyclotomic quotient rings.
Consequently both factors are domains and have connected prime spectra.
This does not yet assert geometric connectedness of a production component.
-/

noncomputable section
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularLevelThreeComponentConjugate
open StandardModularFineLevelThreeScheme StandardModularLevelThreeComponentSplit
open scoped TensorProduct
-- Mathlib Dec 2026: `≃ₐ` asks for bare `Add`/`Mul`/`SMul`; searching them on these localized and
-- tensor rings directly times out, so read them off the ring and algebra structures.
local instance : Add CoordinateRing := Distrib.toAdd
local instance : Mul CoordinateRing := Distrib.toMul
local instance : SMul ℚ CoordinateRing := Algebra.toSMul
local instance : Add R := Distrib.toAdd
local instance : Mul R := Distrib.toMul
local instance : SMul ℚ R := Algebra.toSMul

def conjugation : ℂ ≃ₐ[ℚ] ℂ :=
  AlgEquiv.ofCommutes (e := (starRingAut : ℂ ≃+* ℂ)) (by intro x; simp)
def tensorConjugation : R ≃ₐ[ℚ] R :=
  Algebra.TensorProduct.congr conjugation (AlgEquiv.refl : CoordinateRing ≃ₐ[ℚ] CoordinateRing)
theorem conjugation_root : tensorConjugation universalRoot = universalRoot := by
  simp [tensorConjugation, universalRoot, conjugation]
theorem conjugation_scalar (z : ℂ) :
    tensorConjugation (algebraMap ℂ R z) = algebraMap ℂ R (star z) := by
  simp [tensorConjugation, conjugation, Algebra.TensorProduct.algebraMap_apply]
theorem conjugation_factor : tensorConjugation firstFactor = secondFactor := by
  rw [firstFactor, map_sub, conjugation_root, conjugation_scalar]
  have h := congrArg (algebraMap ℂ R) root_conjugate
  simp only [map_add, map_one, map_zero] at h
  unfold secondFactor
  linear_combination -h
theorem conjugation_ideal :
    secondIdeal = firstIdeal.map tensorConjugation.toRingEquiv.toRingHom := by
  simp only [firstIdeal, secondIdeal, Ideal.map_span, Set.image_singleton]
  rw [show tensorConjugation.toRingEquiv.toRingHom firstFactor = secondFactor from
    conjugation_factor]
def factorConjugation : (R ⧸ firstIdeal) ≃+* (R ⧸ secondIdeal) :=
  Ideal.quotientEquiv firstIdeal secondIdeal tensorConjugation.toRingEquiv conjugation_ideal
theorem secondFactor_isDomain : IsDomain (R ⧸ secondIdeal) := by
  letI := StandardModularLevelThreeComponentCurve.firstFactor_isDomain
  exact Function.Injective.isDomain factorConjugation.symm
    factorConjugation.symm.injective
theorem firstFactor_connected : ConnectedSpace (PrimeSpectrum (R ⧸ firstIdeal)) := by
  letI := StandardModularLevelThreeComponentCurve.firstFactor_isDomain
  infer_instance
theorem secondFactor_connected : ConnectedSpace (PrimeSpectrum (R ⧸ secondIdeal)) := by
  letI := secondFactor_isDomain
  infer_instance
end VasiuICM.StandardModularLevelThreeComponentConjugate

