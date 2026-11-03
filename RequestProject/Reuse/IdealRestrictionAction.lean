import RequestProject.Reuse.IdealEnlargementDividedGeneration

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (H I : Ideal A) (hHI : H ≤ I) (σ : A →+* A)
    (δH : H →ₛₗ[σ] A) (δI : I →ₛₗ[σ] A)
    (QH QI : Submodule A P) (hinc : QH ≤ QI)
    (D : QI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)

theorem idealRestriction_action
    (hδ : ∀ a : H, δI ⟨a,hHI a.property⟩ = δH a)
    (hact : ∀ (a : I) (v : P) (q : QI), (q:P) = (a:A) • v → D q = δI a • F v)
    (a : H) (v : P) (q : QH) (hq : (q:P) = (a:A) • v) :
    (D.comp (Submodule.inclusion hinc)) q = δH a • F v := by
  have hh := hact ⟨a,hHI a.property⟩ v (Submodule.inclusion hinc q) hq
  rw [hδ] at hh
  exact hh
end VasiuICM
