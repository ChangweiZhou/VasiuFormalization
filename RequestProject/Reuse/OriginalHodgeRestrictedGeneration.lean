import RequestProject.Reuse.OriginalHodgeRestrictedGenerationValue
import RequestProject.Reuse.IdealRestrictionAction
import RequestProject.Reuse.OriginalHodgePreimageEnlargement
import RequestProject.Reuse.IdealEnlargementDividedGeneration

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (H I : Ideal A) (hHI : H ≤ I) (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (VI : Submodule (A ⧸ I) (P ⧸ (I • (⊤ : Submodule A P))))
    (hV : Set.image (idealProductQuotientFactor A P H I hHI) (V : Set _) = (VI : Set _))
    (σ : A →+* A) (δH : H →ₛₗ[σ] A) (δI : I →ₛₗ[σ] A)
    (hδ : ∀ a : H, δI ⟨a,hHI a.property⟩ = δH a) (z : H) (hz : δH z = 1)
local notation "QH" => V.comap (idealProductQuotientProjection A P H)
local notation "QI" => VI.comap (idealProductQuotientProjection A P I)
include hV hδ hz e in
theorem originalHodge_restrictedDivided_generation
    (D : QI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P) (q : QI), (q:P) = (a:A) • v → D q = δI a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ hinc : QH ≤ QI,
      Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ ∧
      ∀ (a : H) (v : P) (q : QH), (q:P) = (a:A) • v →
        (D.comp (Submodule.inclusion hinc)) q = δH a • F v := by
  have hsup := originalHodgePreimage_enlargement A P H I hHI l t e V VI hV
  have hinc : QH ≤ QI := le_trans le_sup_left hsup.le
  refine ⟨hinc, ?_, ?_⟩
  · exact originalHodge_restrictedDivided_generationValue A P H I hHI l t e V VI hV
      σ δH δI hδ z hz hinc D F hact hD
  · exact idealRestriction_action A P H I hHI σ δH δI QH QI hinc D F hδ hact
end VasiuICM
