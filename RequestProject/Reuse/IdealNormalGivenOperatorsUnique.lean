import RequestProject.Reuse.IdealNormalGivenFrobeniusRecovery

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*)
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalGivenFrobenius_unique
    (F1 : I →ₛₗ[σ] A) (D D' : Q →ₛₗ[σ] P) (F F' : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hact' : ∀ (a : I) (v : P), D' (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F' v)
    (e : I) (he : F1 e = 1)
    (hrep : idealNormalGivenRepresentation A I σ l t D F = idealNormalGivenRepresentation A I σ l t D' F') :
    F = F' := by
  apply LinearMap.ext
  intro v
  rw [idealNormalGivenRepresentation_recover_frobenius A I σ l t F1 D F hact e he (σ (e:A)) rfl,
    idealNormalGivenRepresentation_recover_frobenius A I σ l t F1 D' F' hact' e he (σ (e:A)) rfl,hrep]

theorem idealNormalGivenDivided_unique [Fintype t]
    (F1 : I →ₛₗ[σ] A) (D D' : Q →ₛₗ[σ] P) (F F' : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hact' : ∀ (a : I) (v : P), D' (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F' v)
    (hrep : idealNormalGivenRepresentation A I σ l t D F = idealNormalGivenRepresentation A I σ l t D' F') :
    D = D' := by
  classical
  apply LinearMap.ext
  intro q
  obtain ⟨v,rfl⟩ := (idealNormalCoordinateEquiv A I l t).surjective q
  rw [idealNormalGivenRepresentation_divided_expansion A I σ l t F1 D F hact,
    idealNormalGivenRepresentation_divided_expansion A I σ l t F1 D' F' hact',hrep]

end VasiuICM
