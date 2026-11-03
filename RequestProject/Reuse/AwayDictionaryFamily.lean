import RequestProject.Reuse.LocalizationCommSemiringCoherence
import RequestProject.Reuse.RingEquivSourceTransport
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
universe u
namespace VasiuICM

/-- Only the canonical dictionaries vary; the element and localization construction do not. -/
def awayDictionaryCarrier {L : Type u} (c : CommSemiring L) (x : L) : Type u :=
  @Localization.Away L c.toCommMonoid x

def awayDictionaryMul {L : Type u} (c : CommSemiring L) (x : L) :
    Mul (awayDictionaryCarrier c x) := by
  letI := c
  exact inferInstanceAs (Mul (Localization.Away x))

def awayDictionaryAdd {L : Type u} (c : CommSemiring L) (x : L) :
    Add (awayDictionaryCarrier c x) := by
  letI := c
  exact inferInstanceAs (Add (Localization.Away x))

def awayDictionaryImage {L : Type u} (c : CommSemiring L) (x a : L) :
    awayDictionaryCarrier c x := by
  letI := c
  exact algebraMap L (Localization.Away x) a

theorem awayDictionary_carrier_eq {L : Type u} (c c' : CommSemiring L)
    (h : c = c') (x : L) : awayDictionaryCarrier c x = awayDictionaryCarrier c' x := by
  cases h
  rfl

theorem awayDictionary_mul_heq {L : Type u} (c c' : CommSemiring L)
    (h : c = c') (x : L) : HEq (awayDictionaryMul c x) (awayDictionaryMul c' x) := by
  cases h
  rfl

theorem awayDictionary_add_heq {L : Type u} (c c' : CommSemiring L)
    (h : c = c') (x : L) : HEq (awayDictionaryAdd c x) (awayDictionaryAdd c' x) := by
  cases h
  rfl

theorem awayDictionary_image_heq {L : Type u} (c c' : CommSemiring L)
    (h : c = c') (x a : L) : HEq (awayDictionaryImage c x a) (awayDictionaryImage c' x a) := by
  cases h
  rfl

end VasiuICM
#print axioms VasiuICM.awayDictionary_carrier_eq
#print axioms VasiuICM.awayDictionary_mul_heq
#print axioms VasiuICM.awayDictionary_add_heq
#print axioms VasiuICM.awayDictionary_image_heq
