import RequestProject.Reuse.IdealEnlargementMorphismDivided

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    [AddCommGroup P'] [Module A P'] (I : Ideal A) (σ : A →+* A) (δ : I →ₛₗ[σ] A)
    (QH QI : Submodule A P) (QH' QI' : Submodule A P')
    (hinc : QH ≤ QI) (hinc' : QH' ≤ QI')
    (hI : idealModuleProduct A P I ≤ QI) (hI' : idealModuleProduct A P' I ≤ QI')
    (hsup : QH ⊔ idealModuleProduct A P I = QI)
    (D : QI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (D' : QI' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P')
    (g : P →ₗ[A] P') (gH : QH →ₗ[A] QH')
    (hgH : ∀ q : QH, (gH q : P') = g (q:P))

include hsup hgH in
theorem idealEnlargement_morphism_existsUnique
    (hact : ∀ (a : I) (v : P),
      D ⟨(a:A) • v,hI (Submodule.smul_mem_smul a.property (show v ∈ (⊤ : Submodule A P) from trivial))⟩ = δ a • F v)
    (hact' : ∀ (a : I) (v : P'),
      D' ⟨(a:A) • v,hI' (Submodule.smul_mem_smul a.property (show v ∈ (⊤ : Submodule A P') from trivial))⟩ = δ a • F' v)
    (hF : ∀ v, g (F v) = F' (g v))
    (hDH : ∀ q : QH, g (D (Submodule.inclusion hinc q)) = D' (Submodule.inclusion hinc' (gH q))) :
    ∃! gI : QI →ₗ[A] QI', (∀ q : QI, (gI q : P') = g (q:P)) ∧
      (∀ q : QH, gI (Submodule.inclusion hinc q) = Submodule.inclusion hinc' (gH q)) ∧
      ∀ q : QI, g (D q) = D' (gI q) := by
  obtain ⟨gI,hgI,hi⟩ := idealEnlargement_morphism_exists A P P' I QH QI QH' QI'
    hinc hinc' hsup hI' g gH hgH
  refine ⟨gI,⟨hgI,hi,?_⟩,?_⟩
  · exact idealEnlargement_morphism_divided A P P' I σ δ QH QI QH' QI' hinc hinc' hI hI' hsup
      D F D' F' g gH gI hgH hgI hact hact' hF hDH
  · intro gI' h
    exact idealEnlargement_morphism_unique A P P' QI QI' g gI' gI h.1 hgI
end VasiuICM
