import RequestProject.Reuse.IdealNormalTargetRepresentation
import RequestProject.Reuse.IdealNormalGivenFrobeniusRecovery

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) (N : Type*) [AddCommGroup N] [Module A N]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalTargetRepresentation_recover_frobenius
    (F1 : I →ₛₗ[σ] A) (D : Q →ₛₗ[σ] N) (F : P →ₛₗ[σ] N)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (e : I) (he : F1 e = 1) (θ : A) (hθ : σ (e : A) = θ) (v : P) :
    F v = θ • idealNormalTargetRepresentation A I σ l t N D F (v.1,0) +
      idealNormalTargetRepresentation A I σ l t N D F (0,v.2) := by
  have h := hact e v
  rw [he,one_smul,← idealNormalCoordinateEquiv_scalar,idealNormalScalarElement_split,
    map_add,map_smul,map_add,LinearMap.map_smulₛₗ,hθ,
    idealNormalCoordinateEquiv_scalar,hact,he,one_smul] at h
  rw [idealNormalTargetRepresentation_left,idealNormalTargetRepresentation_right]
  exact h.symm

end VasiuICM
