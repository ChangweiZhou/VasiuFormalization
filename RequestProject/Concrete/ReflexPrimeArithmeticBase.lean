import RequestProject.Concrete.ReflexNumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

namespace VasiuICM
open NumberField

noncomputable instance ReflexNumberField.instNumberField (E : ReflexNumberField) :
    NumberField E.field := ⟨⟩


structure ReflexPrimeDatum (E : ReflexNumberField) where
  /-- The actual prime ideal of `𝓞 E`. -/
  prime : Ideal (𝓞 E.field)
  /-- It is actually prime. -/
  isPrime : prime.IsPrime

attribute [instance] ReflexPrimeDatum.isPrime

/-- **`O_(v)`**: the actual localization of the actual ring of integers of the
actual reflex field at the actual prime `v`. -/
noncomputable abbrev ReflexPrimeDatum.localRing {E : ReflexNumberField}
    (w : ReflexPrimeDatum E) : Type := Localization.AtPrime w.prime

end VasiuICM
