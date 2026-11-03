import RequestProject.Reuse.CompletionExtendedMaximalIdeal
import Mathlib.RingTheory.AdicCompletion.LocalRing

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) [I.IsMaximal]

/-- Localness of the literal completion, produced from the same extended ideal. -/
def completionLocalRingData (hI : I.FG) : IsLocalRing (AdicCompletion I A) := by
  letI := completion_extendedIdeal_isMaximal A I hI
  letI := PinnedCompletion.selfComplete_of_fg I hI
  exact isLocalRing_of_isAdicComplete_maximal (I.map (algebraMap A (AdicCompletion I A)))

theorem completion_maximalIdeal_eq_extended (hI : I.FG) :
    letI := completionLocalRingData A I hI
    IsLocalRing.maximalIdeal (AdicCompletion I A) =
      I.map (algebraMap A (AdicCompletion I A)) := by
  letI := completionLocalRingData A I hI
  exact (IsLocalRing.eq_maximalIdeal (completion_extendedIdeal_isMaximal A I hI)).symm

theorem completion_natCast_not_mem_maximal_pow (hI : I.FG) (p n : ℕ)
    (hp : (p : A) ∉ I ^ n) :
    letI := completionLocalRingData A I hI
    (p : AdicCompletion I A) ∉ IsLocalRing.maximalIdeal (AdicCompletion I A) ^ n := by
  letI := completionLocalRingData A I hI
  rw [completion_maximalIdeal_eq_extended A I hI]
  exact completion_natCast_not_mem_extended_pow A I p n hp
end VasiuICM
#print axioms VasiuICM.completionLocalRingData
#print axioms VasiuICM.completion_maximalIdeal_eq_extended
#print axioms VasiuICM.completion_natCast_not_mem_maximal_pow
