import RequestProject.Reuse.WittRestrictedAdditionClosure
import RequestProject.Reuse.WittRestrictedNegation
import RequestProject.Reuse.WittRestrictedMultiplication

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittIdealRestricted_zero (J : Ideal A) :
    wittIdealRestricted p A J 0 := by
  constructor
  · intro n
    simp only [WittVector.zero_coeff]
    exact J.zero_mem
  · intro N
    exact ⟨0,fun n _ => by simpa only [WittVector.zero_coeff] using! (J^N).zero_mem⟩

theorem wittIdealRestricted_neg (J : Ideal A) (x : WittVector p A)
    (hx : wittIdealRestricted p A J x) : wittIdealRestricted p A J (-x) := by
  constructor
  · apply (wittCoefficients_mem_ideal_iff p A J (-x)).mpr
    rw [map_neg, (wittCoefficients_mem_ideal_iff p A J x).mp hx.1, neg_zero]
  · exact wittRestricted_neg_tail p A J x hx

theorem wittIdealRestricted_mul (J : Ideal A) (x y : WittVector p A)
    (hx : wittIdealRestricted p A J x) : wittIdealRestricted p A J (x*y) := by
  constructor
  · apply (wittCoefficients_mem_ideal_iff p A J (x*y)).mpr
    rw [map_mul, (wittCoefficients_mem_ideal_iff p A J x).mp hx.1, zero_mul]
  · exact wittRestricted_mul_tail p A J x y hx

def wittRestrictedIdeal (J : Ideal A) : Ideal (WittVector p A) where
  carrier := {w | wittIdealRestricted p A J w}
  zero_mem' := wittIdealRestricted_zero p A J
  add_mem' := fun hx hy => wittIdealRestricted_add p A J _ _ hx hy
  smul_mem' := by
    intro a b hb
    change wittIdealRestricted p A J (a*b)
    rw [mul_comm]
    exact wittIdealRestricted_mul p A J b a hb

theorem mem_wittRestrictedIdeal (J : Ideal A) (w : WittVector p A) :
    w ∈ wittRestrictedIdeal p A J ↔ wittIdealRestricted p A J w := Iff.rfl

end VasiuICM
