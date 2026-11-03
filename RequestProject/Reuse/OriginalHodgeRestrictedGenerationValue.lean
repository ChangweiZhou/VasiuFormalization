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
theorem originalHodge_restrictedDivided_generationValue
    (hinc : QH ≤ QI) (D : QI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P) (q : QI), (q:P) = (a:A) • v → D q = δI a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ := by
  have hsup := originalHodgePreimage_enlargement A P H I hHI l t e V VI hV
  have hI : idealModuleProduct A P I ≤ QI := le_trans le_sup_right hsup.le
  exact idealEnlargement_restrictedDivided_generation A P σ I QH QI hinc hI δI D F
    (fun a v => hact a v _ rfl) ⟨z,hHI z.property⟩ ((hδ z).trans hz)
    (fun v => idealProductQuotientPreimage_scalar_mem A P H V z v) hsup hD
end VasiuICM
