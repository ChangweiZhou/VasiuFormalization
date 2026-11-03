import RequestProject.Reuse.OriginalSubmoduleQuotientImage
import RequestProject.Reuse.OriginalHodgePreimageEnlargement

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (H I : Ideal A) (hHI : H ≤ I) (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (Q : Submodule A P) (hIP : idealModuleProduct A P I ≤ Q)
    (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (hV : Set.image (idealProductQuotientFactor A P H I hHI) (V : Set _) =
      (Q.map (idealProductQuotientProjection A P I) : Set _))
include e hV hIP in
theorem originalHodgeSubmodule_enlargement :
    V.comap (idealProductQuotientProjection A P H) ⊔ idealModuleProduct A P I = Q := by
  have h := originalHodgePreimage_enlargement A P H I hHI l t e V
    (Q.map (idealProductQuotientProjection A P I)) hV
  exact h.trans (originalSubmodule_quotientImage_preimage A P I Q hIP)
end VasiuICM
