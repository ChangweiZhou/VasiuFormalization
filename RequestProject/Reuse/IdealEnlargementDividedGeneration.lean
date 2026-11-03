import RequestProject.Reuse.FrameKernelSubmoduleCertificate

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    (σ : A →+* A) (I : Ideal A) (QH QI : Submodule A P)
    (hinc : QH ≤ QI) (hI : idealModuleProduct A P I ≤ QI)
    (δ : I →ₛₗ[σ] A) (D : QI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)

theorem idealEnlargement_restrictedDivided_generation
    (hact : ∀ (a : I) (v : P),
      D ⟨(a:A) • v, hI (Submodule.smul_mem_smul a.property (show v ∈ (⊤ : Submodule A P) from trivial))⟩ = δ a • F v)
    (e : I) (he : δ e = 1) (hE : ∀ v : P, (e:A) • v ∈ QH)
    (hsup : QH ⊔ idealModuleProduct A P I = QI)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ := by
  let Z := Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc)))
  have hF : ∀ v, F v ∈ Z := by
    intro v
    rw [← one_smul A (F v), ← he, ← hact e v]
    exact Submodule.subset_span ⟨⟨(e:A) • v,hE v⟩,rfl⟩
  have hIP : ∀ y (hy : y ∈ idealModuleProduct A P I), D ⟨y,hI hy⟩ ∈ Z := by
    intro y hy
    induction hy using Submodule.smul_induction_on' with
    | smul a ha v hv =>
        rw [hact ⟨a,ha⟩ v]
        exact Z.smul_mem _ (hF v)
    | add x hx y hy hxD hyD =>
        change D (⟨x,hI hx⟩ + ⟨y,hI hy⟩) ∈ Z
        rw [map_add]
        exact Z.add_mem hxD hyD
  apply le_antisymm le_top
  rw [← hD]
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  have hq : (q:P) ∈ QH ⊔ idealModuleProduct A P I := hsup.symm ▸ q.property
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hq
  have hxy' : q = (⟨x,hinc hx⟩ : QI) + ⟨y,hI hy⟩ := Subtype.ext hxy.symm
  rw [hxy',map_add]
  exact Z.add_mem (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩) (hIP y hy)
end VasiuICM
