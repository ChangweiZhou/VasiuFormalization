import RequestProject.Reuse.WittRestrictedAddition

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittCoefficients_mem_ideal_iff (J : Ideal A) (w : WittVector p A) :
    (∀ n, w.coeff n ∈ J) ↔ WittVector.map (Ideal.Quotient.mk J) w = 0 := by
  constructor
  · intro h
    apply WittVector.ext
    intro n
    rw [WittVector.map_coeff, WittVector.zero_coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h n)
  · intro h n
    have hc := congrArg (fun z : WittVector p (A ⧸ J) => z.coeff n) h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [WittVector.map_coeff, WittVector.zero_coeff] using! hc

theorem wittIdealRestricted_add (J : Ideal A) (x y : WittVector p A)
    (hx : wittIdealRestricted p A J x) (hy : wittIdealRestricted p A J y) :
    wittIdealRestricted p A J (x+y) := by
  constructor
  · apply (wittCoefficients_mem_ideal_iff p A J (x+y)).mpr
    rw [map_add, (wittCoefficients_mem_ideal_iff p A J x).mp hx.1,
      (wittCoefficients_mem_ideal_iff p A J y).mp hy.1, add_zero]
  · exact wittRestricted_add_tail p A J x y hx hy

end VasiuICM
