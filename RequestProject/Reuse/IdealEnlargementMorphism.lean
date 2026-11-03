import RequestProject.Reuse.FrameKernelSubmoduleCertificate

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
    [AddCommGroup P'] [Module A P'] (I : Ideal A)
    (QH QI : Submodule A P) (QH' QI' : Submodule A P')
    (hinc : QH ≤ QI) (hinc' : QH' ≤ QI')
    (hsup : QH ⊔ idealModuleProduct A P I = QI)
    (hI' : idealModuleProduct A P' I ≤ QI')
    (g : P →ₗ[A] P') (gH : QH →ₗ[A] QH') (hgH : ∀ q : QH, (gH q : P') = g (q:P))

include hsup hI' hgH in
theorem idealEnlargement_morphism_exists :
    ∃ gI : QI →ₗ[A] QI', (∀ q : QI, (gI q : P') = g (q:P)) ∧
      ∀ q : QH, gI (Submodule.inclusion hinc q) = Submodule.inclusion hinc' (gH q) := by
  have hIP : ∀ x ∈ idealModuleProduct A P I, g x ∈ QI' := by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha v hv
      rw [map_smul]
      exact hI' (Submodule.smul_mem_smul ha (show g v ∈ (⊤ : Submodule A P') from trivial))
    · intro x y hx hy
      rw [map_add]
      exact QI'.add_mem hx hy
  have hgQI : ∀ q : QI, g (q:P) ∈ QI' := by
    intro q
    have hq : (q:P) ∈ QH ⊔ idealModuleProduct A P I := hsup.symm ▸ q.property
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hq
    rw [← hxy,map_add]
    apply QI'.add_mem
    · rw [← hgH ⟨x,hx⟩]
      exact hinc' (gH ⟨x,hx⟩).property
    · exact hIP y hy
  let gI : QI →ₗ[A] QI' := (g.comp QI.subtype).codRestrict QI' hgQI
  refine ⟨gI,fun q => rfl,?_⟩
  intro q
  apply Subtype.ext
  exact (hgH q).symm
theorem idealEnlargement_morphism_unique
    (gI₁ gI₂ : QI →ₗ[A] QI')
    (h₁ : ∀ q : QI, (gI₁ q : P') = g (q:P))
    (h₂ : ∀ q : QI, (gI₂ q : P') = g (q:P)) : gI₁ = gI₂ := by
  apply LinearMap.ext
  intro q
  exact Subtype.ext ((h₁ q).trans (h₂ q).symm)

end VasiuICM
