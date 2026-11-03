import RequestProject.Reuse.FiniteCoordinateReductionKernel

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) (J : Ideal B) (l t : Type*)

theorem idealNormalInclusion_mem_iff (v : (l → A) × (t → A)) :
    v ∈ LinearMap.range (idealNormalInclusion A I l t) ↔ ∀ j, v.2 j ∈ I := by
  constructor
  · rintro ⟨w,rfl⟩ j
    exact (w.2 j).property
  · intro h
    exact ⟨(v.1,fun j => ⟨v.2 j,h j⟩),rfl⟩

theorem idealNormalCoordinate_preimage (hIJ : Ideal.comap f J = I) :
    (LinearMap.range (idealNormalInclusion B J l t)).comap (finiteCoordinateReduction A B f l t) =
      LinearMap.range (idealNormalInclusion A I l t) := by
  apply Submodule.ext
  intro v
  change finiteCoordinateReduction A B f l t v ∈ LinearMap.range (idealNormalInclusion B J l t) ↔ _
  rw [idealNormalInclusion_mem_iff,idealNormalInclusion_mem_iff]
  apply forall_congr'
  intro j
  change f (v.2 j) ∈ J ↔ v.2 j ∈ I
  rw [← hIJ]
  rfl

end VasiuICM
