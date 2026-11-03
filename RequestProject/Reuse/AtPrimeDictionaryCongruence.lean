import Mathlib.RingTheory.Localization.AtPrime.Basic
noncomputable section
namespace VasiuICM
universe u
variable {A B : Type u} (cA : CommRing A) (cB : CommRing B)
variable (qA : @Ideal A cA.toCommSemiring.toSemiring)
  (qB : @Ideal B cB.toCommSemiring.toSemiring)
variable (hpA : @Ideal.IsPrime A cA.toCommSemiring.toSemiring qA)
  (hpB : @Ideal.IsPrime B cB.toCommSemiring.toSemiring qB)
variable (e : A = B) (hc : HEq cA cB) (hq : HEq qA qB)
include e hc hq

theorem atPrime_dictionary_carrier :
    @Localization.AtPrime A cA.toCommSemiring qA hpA =
      @Localization.AtPrime B cB.toCommSemiring qB hpB := by
  cases e
  cases eq_of_heq hc
  cases eq_of_heq hq
  rfl

theorem atPrime_dictionary_ring :
    HEq (letI := cA; letI := hpA; (inferInstance : CommRing (Localization.AtPrime qA)))
      (letI := cB; letI := hpB; (inferInstance : CommRing (Localization.AtPrime qB))) := by
  cases e
  cases eq_of_heq hc
  cases eq_of_heq hq
  rfl

theorem atPrime_dictionary_algebraMap :
    HEq (letI := cA; letI := hpA; algebraMap A (Localization.AtPrime qA))
      (letI := cB; letI := hpB; algebraMap B (Localization.AtPrime qB)) := by
  cases e
  cases eq_of_heq hc
  cases eq_of_heq hq
  rfl

theorem atPrime_dictionary_natCast (n : ℕ) :
    HEq (letI := cA; letI := hpA; (n : Localization.AtPrime qA))
      (letI := cB; letI := hpB; (n : Localization.AtPrime qB)) := by
  cases e
  cases eq_of_heq hc
  cases eq_of_heq hq
  rfl

theorem atPrime_dictionary_algebraMap_apply (fA : A) (fB : B) (hf : HEq fA fB) :
    HEq (letI := cA; letI := hpA; algebraMap A (Localization.AtPrime qA) fA)
      (letI := cB; letI := hpB; algebraMap B (Localization.AtPrime qB) fB) := by
  cases e
  cases eq_of_heq hc
  cases eq_of_heq hq
  cases eq_of_heq hf
  rfl
end VasiuICM
#print axioms VasiuICM.atPrime_dictionary_carrier
#print axioms VasiuICM.atPrime_dictionary_ring
#print axioms VasiuICM.atPrime_dictionary_algebraMap
#print axioms VasiuICM.atPrime_dictionary_natCast
#print axioms VasiuICM.atPrime_dictionary_algebraMap_apply
