import RequestProject.Vasiu.OriginalCoefficientCarrierComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Properness of the ORIGINAL scalar extension of each actual coefficient
model. This does not assert properness of the coefficient model itself. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))
  {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)

include he in
theorem model_originalScalarExtension_isProper :
    IsProper (pullback.snd p0 (Spec.map (CommRingCat.ofHom (algebraMap D R)))) := by
  have hb : pullback.snd p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) =
      e.hom ≫ A.hom := by
    rw [← he]
    simp
  rw [hb]
  infer_instance

include he in
theorem coefficient_originalScalarExtension_isProper
    (k : (FiniteCoefficientIndex D R)ᵒᵖ) :
    IsProper (pullback.snd
      (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
      ((finiteCoefficientSpecCone D R).π.app k)) := by
  let eK := A.coefficientCarrierComparison p0 e k
  have hK : eK.inv ≫ pullback.snd _ _ = A.hom :=
    A.coefficientCarrierComparison_inv_snd p0 e k he
  have hb : pullback.snd
      (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
      ((finiteCoefficientSpecCone D R).π.app k) = eK.hom ≫ A.hom := by
    rw [← hK]
    simp
  rw [hb]
  infer_instance

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.model_originalScalarExtension_isProper
#print axioms VasiuICM.AbelianSchemeCore.coefficient_originalScalarExtension_isProper
