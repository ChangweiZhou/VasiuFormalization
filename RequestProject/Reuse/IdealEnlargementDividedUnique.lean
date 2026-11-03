import RequestProject.Reuse.IdealEnlargementMorphismDivided

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (I : Ideal A) (σ : A →+* A) (δ : I →ₛₗ[σ] A)
    (QH QI : Submodule A P) (hinc : QH ≤ QI)
    (hI : idealModuleProduct A P I ≤ QI)
    (hsup : QH ⊔ idealModuleProduct A P I = QI)
    (D D' : QI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
include hsup in
theorem idealEnlargement_divided_unique
    (hact : ∀ (a : I) (v : P),
      D ⟨(a:A) • v,hI (Submodule.smul_mem_smul a.property (show v ∈ (⊤ : Submodule A P) from trivial))⟩ = δ a • F v)
    (hact' : ∀ (a : I) (v : P),
      D' ⟨(a:A) • v,hI (Submodule.smul_mem_smul a.property (show v ∈ (⊤ : Submodule A P) from trivial))⟩ = δ a • F v)
    (hres : ∀ q : QH, D (Submodule.inclusion hinc q) = D' (Submodule.inclusion hinc q)) :
    D = D' := by
  apply LinearMap.ext
  exact idealEnlargement_morphism_divided A P P I σ δ QH QI QH QI hinc hinc hI hI hsup
    D F D' F LinearMap.id LinearMap.id LinearMap.id (fun _ => rfl) (fun _ => rfl)
    hact hact' (fun _ => rfl) hres
end VasiuICM
