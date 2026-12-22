import RequestProject.Reuse.WittRestrictedIdeal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [CommRing k]

def wittSectionRestrictedSubring (ρ : A →+* k)
    (s : WittVector p k →+* WittVector p A) : Subring (WittVector p A) where
  carrier := wittSectionRestrictedCarrier p A k ρ s
  zero_mem' := by
    refine ⟨0, ?_⟩
    simpa only [map_zero, sub_zero] using! wittIdealRestricted_zero p A (RingHom.ker ρ)
  one_mem' := by
    refine ⟨1, ?_⟩
    simpa only [map_one, sub_self] using! wittIdealRestricted_zero p A (RingHom.ker ρ)
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, ?_⟩
    have he : x+y-s (a+b) = (x-s a)+(y-s b) := by rw [map_add]; ring
    rw [he]
    exact wittIdealRestricted_add p A (RingHom.ker ρ) _ _ ha hb
  neg_mem' := by
    rintro x ⟨a,ha⟩
    refine ⟨-a, ?_⟩
    have he : -x-s (-a) = -(x-s a) := by rw [map_neg]; ring
    rw [he]
    exact wittIdealRestricted_neg p A (RingHom.ker ρ) _ ha
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b, ?_⟩
    have he : x*y-s (a*b) = (x-s a)*y + (y-s b)*s a := by rw [map_mul]; ring
    rw [he]
    exact wittIdealRestricted_add p A (RingHom.ker ρ) _ _
      (wittIdealRestricted_mul p A (RingHom.ker ρ) _ y ha)
      (wittIdealRestricted_mul p A (RingHom.ker ρ) _ (s a) hb)

theorem mem_wittSectionRestrictedSubring (ρ : A →+* k)
    (s : WittVector p k →+* WittVector p A) (w : WittVector p A) :
    w ∈ wittSectionRestrictedSubring p A k ρ s ↔
      w ∈ wittSectionRestrictedCarrier p A k ρ s := Iff.rfl

end VasiuICM
