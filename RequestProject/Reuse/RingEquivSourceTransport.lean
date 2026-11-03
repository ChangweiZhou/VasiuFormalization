import Mathlib.Algebra.Ring.Equiv

namespace VasiuICM
universe u v
variable {A A' : Type u} {B : Type v}
variable (mA : Mul A) (mA' : Mul A') (mB : Mul B)
variable (aA : Add A) (aA' : Add A') (aB : Add B)
variable (h : A = A') (hm : HEq mA mA') (ha : HEq aA aA')

/-- Transport the original map, without choosing a different equivalence. -/
def ringEquivSourceTransport (e : @RingEquiv A B mA mB aA aB) :
    @RingEquiv A' B mA' mB aA' aB := by
  cases h
  cases eq_of_heq hm
  cases eq_of_heq ha
  exact e

theorem ringEquivSourceTransport_heq (e : @RingEquiv A B mA mB aA aB) :
    HEq e (ringEquivSourceTransport mA mA' mB aA aA' aB h hm ha e) := by
  cases h
  cases eq_of_heq hm
  cases eq_of_heq ha
  rfl

theorem ringEquivSourceTransport_apply (e : @RingEquiv A B mA mB aA aB)
    (x : A) (x' : A') (hx : HEq x x') :
    e x = (ringEquivSourceTransport mA mA' mB aA aA' aB h hm ha e) x' := by
  cases h
  cases eq_of_heq hm
  cases eq_of_heq ha
  cases eq_of_heq hx
  rfl

end VasiuICM
#print axioms VasiuICM.ringEquivSourceTransport
#print axioms VasiuICM.ringEquivSourceTransport_heq
#print axioms VasiuICM.ringEquivSourceTransport_apply
