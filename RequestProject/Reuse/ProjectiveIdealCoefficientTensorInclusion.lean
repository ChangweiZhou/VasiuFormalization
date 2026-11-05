import RequestProject.Reuse.IdealCoefficientHodgeCoordinates
import Mathlib.RingTheory.Flat.Basic
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (P : Type uP) [AddCommGroup P] [Module R P] [Module.Projective R P]
  (f : R →+* S) (K : Ideal S)
/-- Projectivity supplies flatness for the literal coefficient ideal inclusion. -/
theorem projectiveIdealCoefficientTensorInclusion_injective :
    letI := Module.compHom S f
    letI := Module.compHom K f
    Function.Injective (idealCoefficientTensorInclusion R P S f K) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  let j : K →ₗ[R] S := {
    toFun := fun z => z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change Function.Injective (j.rTensor P)
  exact Module.Flat.rTensor_preserves_injective_linearMap j Subtype.val_injective
end VasiuICM
set_option pp.universes true
#check @VasiuICM.projectiveIdealCoefficientTensorInclusion_injective
#print axioms VasiuICM.projectiveIdealCoefficientTensorInclusion_injective
