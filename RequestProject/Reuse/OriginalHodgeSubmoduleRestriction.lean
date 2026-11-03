import RequestProject.Reuse.OriginalHodgeSubmoduleGeneration
import RequestProject.Reuse.OriginalHodgeNormalPreimage

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [IsLocalRing A] [AddCommGroup P] [Module A P]
    (H I : Ideal A) (hHI : H ≤ I) (hH : H ≤ Ring.jacobson A)
    (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (Q : Submodule A P) (hIP : idealModuleProduct A P I ≤ Q)
    (V W : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (hVW : IsCompl V W)
    (hV : Set.image (idealProductQuotientFactor A P H I hHI) (V : Set _) =
      (Q.map (idealProductQuotientProjection A P I) : Set _))
    (σ : A →+* A) (δH : H →ₛₗ[σ] A) (δI : I →ₛₗ[σ] A)
    (hδ : ∀ a : H, δI ⟨a,hHI a.property⟩ = δH a) (z : H) (hz : δH z = 1)
local notation "QH" => V.comap (idealProductQuotientProjection A P H)
include e hIP hV hδ hz hVW hH in
theorem originalHodgeSubmodule_restriction
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δI a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ hinc : QH ≤ Q,
      (∃ r s : ℕ, ∃ eH : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
        (QH).comap eH.toLinearMap = LinearMap.range (idealNormalInclusion A H (Fin r) (Fin s))) ∧
      Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ ∧
      ∀ (a : H) (v : P) (q : QH), (q:P) = (a:A) • v →
        (D.comp (Submodule.inclusion hinc)) q = δH a • F v := by
  have hsup := originalHodgeSubmodule_enlargement A P H I hHI l t e Q hIP V hV
  have hinc : QH ≤ Q := le_trans le_sup_left hsup.le
  refine ⟨hinc, ?_, ?_, ?_⟩
  · exact originalHodge_exists_normalPreimage A P H hH l t e V W hVW
  · exact originalHodgeSubmodule_restricted_generation A P H I hHI l t e Q hIP V hV
      σ δH δI hδ z hz hinc D F hact hD
  · exact idealRestriction_action A P H I hHI σ δH δI QH Q hinc D F hδ hact
end VasiuICM
