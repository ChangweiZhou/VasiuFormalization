import RequestProject.Reuse.IdealEnlargementMorphism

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
    (g : P →ₗ[A] P') (gH : QH →ₗ[A] QH') (gI : QI →ₗ[A] QI')
    (hgH : ∀ q : QH, (gH q : P') = g (q:P))
    (hgI : ∀ q : QI, (gI q : P') = g (q:P))

include hsup hgH hgI in
theorem idealEnlargement_morphism_divided
    (hact : ∀ (a : I) (v : P),
      D ⟨(a:A) • v,hI (Submodule.smul_mem_smul a.property (show v ∈ (⊤ : Submodule A P) from trivial))⟩ = δ a • F v)
    (hact' : ∀ (a : I) (v : P'),
      D' ⟨(a:A) • v,hI' (Submodule.smul_mem_smul a.property (show v ∈ (⊤ : Submodule A P') from trivial))⟩ = δ a • F' v)
    (hF : ∀ v, g (F v) = F' (g v))
    (hDH : ∀ q : QH, g (D (Submodule.inclusion hinc q)) = D' (Submodule.inclusion hinc' (gH q))) :
    ∀ q : QI, g (D q) = D' (gI q) := by
  have hQH : ∀ q : QH, g (D (Submodule.inclusion hinc q)) = D' (gI (Submodule.inclusion hinc q)) := by
    intro q
    have hh : gI (Submodule.inclusion hinc q) = Submodule.inclusion hinc' (gH q) :=
      Subtype.ext ((hgI _).trans (hgH q).symm)
    rw [hh]
    exact hDH q
  have hIP : ∀ y (hy : y ∈ idealModuleProduct A P I),
      g (D ⟨y,hI hy⟩) = D' (gI ⟨y,hI hy⟩) := by
    intro y hy
    induction hy using Submodule.smul_induction_on' with
    | smul a ha v hv =>
        have hh : gI ⟨a • v,hI (Submodule.smul_mem_smul ha hv)⟩ =
            (⟨a • g v,hI' (Submodule.smul_mem_smul ha (show g v ∈ (⊤ : Submodule A P') from trivial))⟩ : QI') := by
          apply Subtype.ext
          rw [hgI,map_smul]
        rw [hh,hact ⟨a,ha⟩ v,hact' ⟨a,ha⟩ (g v),map_smul,hF]
    | add x hx y hy hxD hyD =>
        change g (D (⟨x,hI hx⟩ + ⟨y,hI hy⟩)) = D' (gI (⟨x,hI hx⟩ + ⟨y,hI hy⟩))
        simpa only [map_add] using! congrArg₂ (fun a b : P' => a+b) hxD hyD
  intro q
  have hq : (q:P) ∈ QH ⊔ idealModuleProduct A P I := hsup.symm ▸ q.property
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hq
  have hxy' : q = (Submodule.inclusion hinc ⟨x,hx⟩) + ⟨y,hI hy⟩ := Subtype.ext hxy.symm
  rw [hxy']
  simpa only [map_add] using! congrArg₂ (fun a b : P' => a+b) (hQH ⟨x,hx⟩) (hIP y hy)
end VasiuICM
