import RequestProject.Reuse.OriginalHodgeSubmoduleEnlargement
import RequestProject.Reuse.IdealEnlargementDividedGeneration
import RequestProject.Reuse.IdealRestrictionAction

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (H I : Ideal A) (hHI : H ≤ I) (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (Q : Submodule A P) (hIP : idealModuleProduct A P I ≤ Q)
    (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (hV : Set.image (idealProductQuotientFactor A P H I hHI) (V : Set _) =
      (Q.map (idealProductQuotientProjection A P I) : Set _))
    (σ : A →+* A) (δH : H →ₛₗ[σ] A) (δI : I →ₛₗ[σ] A)
    (hδ : ∀ a : H, δI ⟨a,hHI a.property⟩ = δH a) (z : H) (hz : δH z = 1)
local notation "QH" => V.comap (idealProductQuotientProjection A P H)
include e hIP hV hδ hz in
theorem originalHodgeSubmodule_restricted_generation
    (hinc : QH ≤ Q) (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δI a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ := by
  have hsup := originalHodgeSubmodule_enlargement A P H I hHI l t e Q hIP V hV
  exact idealEnlargement_restrictedDivided_generation A P σ I QH Q hinc hIP δI D F
    (fun a v => hact a v _ rfl) ⟨z,hHI z.property⟩ ((hδ z).trans hz)
    (fun v => idealProductQuotientPreimage_scalar_mem A P H V z v) hsup hD
end VasiuICM
