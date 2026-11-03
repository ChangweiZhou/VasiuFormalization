import RequestProject.Reuse.IdealNormalTargetUnique

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) [Fintype t]
  (N : Type*) [AddCommGroup N] [Module A N]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalMorphism_representation_criterion
    (F1 : I →ₛₗ[σ] A) (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (Q' : Submodule A N) (hIQ : ∀ (a : I) (v : N), (a : A) • v ∈ Q')
    (D' : Q' →ₛₗ[σ] N) (F' : N →ₛₗ[σ] N)
    (hact' : ∀ (a : I) (v : N), D' ⟨(a : A) • v,hIQ a v⟩ = F1 a • F' v)
    (f : P →ₗ[A] N) (fq : Q →ₗ[A] Q') (hf : ∀ q : Q, (fq q : N) = f (q : P))
    (e : I) (he : F1 e = 1)
    (hrep : f.comp (idealNormalGivenRepresentation A I σ l t D F) =
      idealNormalTargetRepresentation A I σ l t N (D'.comp fq) (F'.comp f)) :
    f.comp D = D'.comp fq ∧ f.comp F = F'.comp f := by
  have hleft : ∀ (a : I) (v : P), (f.comp D) (idealNormalSubmoduleScalarElement A I l t a v) =
      F1 a • (f.comp F) v := by
    intro a v
    change f (D _) = F1 a • f (F v)
    rw [hact,map_smul]
  have hright : ∀ (a : I) (v : P), (D'.comp fq) (idealNormalSubmoduleScalarElement A I l t a v) =
      F1 a • (F'.comp f) v := by
    intro a v
    have hh : fq (idealNormalSubmoduleScalarElement A I l t a v) = ⟨(a : A) • f v,hIQ a (f v)⟩ := by
      apply Subtype.ext
      rw [hf]
      exact f.map_smul (a : A) v
    change D' (fq _) = F1 a • F' (f v)
    rw [hh,hact']
  have hr : idealNormalTargetRepresentation A I σ l t N (f.comp D) (f.comp F) =
      idealNormalTargetRepresentation A I σ l t N (D'.comp fq) (F'.comp f) := by
    rw [← hrep]
    apply LinearMap.ext
    intro v
    change f (D _) + f (F _) = f (D _ + F _)
    exact (map_add f _ _).symm
  exact ⟨idealNormalTargetDivided_unique A I σ l t N F1 _ _ _ _ hleft hright hr,
    idealNormalTargetFrobenius_unique A I σ l t N F1 _ _ _ _ hleft hright e he hr⟩

end VasiuICM
