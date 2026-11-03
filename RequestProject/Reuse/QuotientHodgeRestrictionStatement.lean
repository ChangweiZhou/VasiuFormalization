import RequestProject.Reuse.QuotientHodgeRestrictedGeneration
import RequestProject.Reuse.LocalQuotientHodgeNormalPreimage

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H I : Ideal A) (hHI : H ≤ I)
    (l t : Type*) [Fintype l] [Fintype t] (σ : A →+* A)
    (δH : H →ₛₗ[σ] A) (δI : I →ₛₗ[σ] A)
local notation "P" => ((l → A) × (t → A))
local notation "RH" => finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t
local notation "RI" => finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t
local notation "φ" => finiteCoordinateReduction (A ⧸ H) (A ⧸ I) (Ideal.Quotient.factor hHI) l t

def QuotientHodgeRestrictionStatement : Prop :=
  ∀ (V W : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H)))
    (VI : Submodule (A ⧸ I) ((l → A ⧸ I) × (t → A ⧸ I))),
    IsCompl V W → Set.image φ (V : Set _) = (VI : Set _) →
    ∀ (D : VI.comap RI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
      (∀ (a : I) (v : P), D ⟨(a:A) • v,quotientHodgePreimage_scalar_mem A I l t VI a v⟩ = δI a • F v) →
      Submodule.span A (Set.range D) = ⊤ →
      ∃ hinc : V.comap RH ≤ VI.comap RI,
        (∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
          (V.comap RH).comap e.toLinearMap = LinearMap.range (idealNormalInclusion A H (Fin r) (Fin s))) ∧
        Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ ∧
        ∀ (a : H) (v : P), (D.comp (Submodule.inclusion hinc))
          ⟨(a:A) • v,quotientHodgePreimage_scalar_mem A H l t V a v⟩ = δH a • F v

theorem quotientHodgeRestrictionStatement_readback :
    QuotientHodgeRestrictionStatement A H I hHI l t σ δH δI ↔
    (∀ (V W : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H)))
    (VI : Submodule (A ⧸ I) ((l → A ⧸ I) × (t → A ⧸ I))),
    IsCompl V W → Set.image φ (V : Set _) = (VI : Set _) →
    ∀ (D : VI.comap RI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
      (∀ (a : I) (v : P), D ⟨(a:A) • v,quotientHodgePreimage_scalar_mem A I l t VI a v⟩ = δI a • F v) →
      Submodule.span A (Set.range D) = ⊤ →
      ∃ hinc : V.comap RH ≤ VI.comap RI,
        (∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
          (V.comap RH).comap e.toLinearMap = LinearMap.range (idealNormalInclusion A H (Fin r) (Fin s))) ∧
        Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ ∧
        ∀ (a : H) (v : P), (D.comp (Submodule.inclusion hinc))
          ⟨(a:A) • v,quotientHodgePreimage_scalar_mem A H l t V a v⟩ = δH a • F v) := Iff.rfl

theorem localQuotientHodgeRestrictionStatement [IsLocalRing A]
    (hH : H ≤ Ring.jacobson A)
    (hδ : ∀ a : H, δI ⟨a,hHI a.property⟩ = δH a)
    (e : H) (he : δH e = 1) :
    QuotientHodgeRestrictionStatement A H I hHI l t σ δH δI := by
  intro V W VI hVW hV D F hact hD
  obtain ⟨hinc,hgen,hactH⟩ := quotientHodge_restrictedDivided_generation A H I hHI l t σ
    V VI hV δH δI hδ D F hact e he hD
  exact ⟨hinc,localQuotientHodge_exists_normalPreimage A H hH l t V W hVW,hgen,hactH⟩
end VasiuICM
