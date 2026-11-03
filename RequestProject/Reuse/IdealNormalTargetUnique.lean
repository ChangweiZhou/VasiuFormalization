import RequestProject.Reuse.IdealNormalTargetRecovery

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) (N : Type*) [AddCommGroup N] [Module A N]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalTargetFrobenius_unique
    (F1 : I →ₛₗ[σ] A) (D D' : Q →ₛₗ[σ] N) (F F' : P →ₛₗ[σ] N)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hact' : ∀ (a : I) (v : P), D' (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F' v)
    (e : I) (he : F1 e = 1)
    (hrep : idealNormalTargetRepresentation A I σ l t N D F = idealNormalTargetRepresentation A I σ l t N D' F') :
    F = F' := by
  apply LinearMap.ext
  intro v
  rw [idealNormalTargetRepresentation_recover_frobenius A I σ l t N F1 D F hact e he (σ (e:A)) rfl,
    idealNormalTargetRepresentation_recover_frobenius A I σ l t N F1 D' F' hact' e he (σ (e:A)) rfl,hrep]

theorem idealNormalTargetDivided_unique [Fintype t]
    (F1 : I →ₛₗ[σ] A) (D D' : Q →ₛₗ[σ] N) (F F' : P →ₛₗ[σ] N)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hact' : ∀ (a : I) (v : P), D' (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F' v)
    (hrep : idealNormalTargetRepresentation A I σ l t N D F = idealNormalTargetRepresentation A I σ l t N D' F') :
    D = D' := by
  classical
  apply LinearMap.ext
  intro q
  obtain ⟨v,rfl⟩ := (idealNormalCoordinateEquiv A I l t).surjective q
  rw [idealNormalTargetRepresentation_divided_expansion A I σ l t N F1 D F hact,
    idealNormalTargetRepresentation_divided_expansion A I σ l t N F1 D' F' hact',hrep]

end VasiuICM
