import RequestProject.Reuse.IdealNormalCoordinatePreimage

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
    (P N : Type*) [AddCommGroup P] [Module A P] [AddCommGroup N] [Module B N]
    (l t : Type*) (r : P →ₛₗ[f] N)
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (ebar : ((l → B) × (t → B)) ≃ₗ[B] N) (V : Submodule B N)

theorem hodgeCoordinate_preimage
    (hred : ∀ v, r (e v) = ebar (finiteCoordinateReduction A B f l t v))
    (hV : ∀ w, ebar w ∈ V ↔ w.2 = 0) :
    (V.comap r).comap e.toLinearMap =
      LinearMap.range (idealNormalInclusion A (RingHom.ker f) l t) := by
  ext v
  change r (e v) ∈ V ↔ _
  rw [hred,hV,idealNormalInclusion_mem_iff]
  constructor
  · intro h j
    exact congrFun h j
  · intro h
    funext j
    exact h j
end VasiuICM
