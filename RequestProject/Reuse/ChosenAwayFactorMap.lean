import Mathlib.RingTheory.Localization.Away.Basic

/- Focused construction. Canonical map between two chosen principal localizations
from genuine divisibility of their original denominators. -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM
variable (A S T : Type) [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] (x y : A)
    [IsLocalization.Away x S] [IsLocalization.Away y T]

def chosenAwayFactorMap (h : x ∣ y) : S →+* T :=
  IsLocalization.Away.lift (g := algebraMap A T) x (IsLocalization.Away.isUnit_of_dvd (S := T) y h)

@[simp] theorem chosenAwayFactorMap_numerator (h : x ∣ y) (a : A) :
    chosenAwayFactorMap A S T x y h (algebraMap A S a) = algebraMap A T a :=
  IsLocalization.Away.lift_eq _ _ _
end VasiuICM
#print axioms VasiuICM.chosenAwayFactorMap_numerator
