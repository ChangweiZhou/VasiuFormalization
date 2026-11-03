import RequestProject.Reuse.IdealNormalGivenRepresentation

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*)
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalScalarElement_split (e : I) (v : P) :
    idealNormalScalarElement A I l t e v = (e : A) • (v.1,0) + idealNormalScalarElement A I l t e (0,v.2) := by
  apply Prod.ext
  · simp [idealNormalScalarElement]
  · simp [idealNormalScalarElement]

theorem idealNormalGivenRepresentation_recover_frobenius
    (F1 : I →ₛₗ[σ] A) (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (e : I) (he : F1 e = 1) (θ : A) (hθ : σ (e : A) = θ) (v : P) :
    F v = θ • idealNormalGivenRepresentation A I σ l t D F (v.1,0) +
      idealNormalGivenRepresentation A I σ l t D F (0,v.2) := by
  have h := hact e v
  rw [he,one_smul,← idealNormalCoordinateEquiv_scalar,idealNormalScalarElement_split,
    map_add,map_smul,map_add,LinearMap.map_smulₛₗ,hθ,
    idealNormalCoordinateEquiv_scalar,hact,he,one_smul] at h
  rw [idealNormalGivenRepresentation_left,idealNormalGivenRepresentation_right]
  exact h.symm

end VasiuICM
