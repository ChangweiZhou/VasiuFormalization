import RequestProject.Vasiu.LocalizedNoetherImage

/-! Invariance of the literal annihilator image under a source ring
equivalence. This does not assert arbitrary base-change invariance. -/
noncomputable section
namespace VasiuICM
variable {C D B : Type*} [CommRing C] [CommRing D] [CommRing B]

theorem annihilator_comap_equiv (E : C ≃+* D) (I : Ideal D) :
    ((I.comap E.toRingHom).annihilator).map E.toRingHom = I.annihilator := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply Submodule.mem_annihilator.mpr
    intro z hz
    obtain ⟨a,rfl⟩ := E.surjective z
    have hzero := Submodule.mem_annihilator.mp hx a hz
    change x*a = 0 at hzero
    change E x * E a = 0
    rw [← map_mul,hzero,map_zero]
  · intro hy
    refine ⟨E.symm y,?_,E.apply_symm_apply y⟩
    apply Submodule.mem_annihilator.mpr
    intro z hz
    change E.symm y*z = 0
    apply E.injective
    rw [map_mul,map_zero,E.apply_symm_apply]
    exact Submodule.mem_annihilator.mp hy (E z) hz

theorem noetherDiagonalImage_comp_equiv (E : C ≃+* D) (f : D →+* B) :
    noetherDiagonalImage (f.comp E.toRingHom) = noetherDiagonalImage f := by
  unfold noetherDiagonalImage
  rw [← RingHom.comap_ker,← Ideal.map_map,annihilator_comap_equiv]

end VasiuICM
#print axioms VasiuICM.annihilator_comap_equiv
#print axioms VasiuICM.noetherDiagonalImage_comp_equiv

