import RequestProject.Reuse.PinnedCompletionFGComplete
import RequestProject.Reuse.CompletionIdealPowerReflection
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) [I.IsMaximal]

/-- The actual extended finitely generated maximal ideal is maximal in the actual completion. -/
theorem completion_extendedIdeal_isMaximal (hI : I.FG) :
    (I.map (algebraMap A (AdicCompletion I A))).IsMaximal := by
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  rw [← PinnedCompletion.ker_evalOne_eq_map I hI]
  exact RingHom.ker_isMaximal_of_surjective (AdicCompletion.evalOneₐ I).toRingHom
    (AdicCompletion.evalOneₐ_surjective I)

/-- Its contraction is the original ideal, with no surrogate completion map. -/
theorem completion_extendedIdeal_comap :
    (I.map (algebraMap A (AdicCompletion I A))).comap
      (algebraMap A (AdicCompletion I A)) = I := by
  ext x
  simpa only [Ideal.mem_comap, pow_one] using!
    completion_map_mem_extended_pow_iff A I 1 x

/-- The same maximal ideal is the kernel of the actual residue evaluation. -/
theorem completion_extendedIdeal_residue_kernel (hI : I.FG) :
    I.map (algebraMap A (AdicCompletion I A)) =
      RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom :=
  (PinnedCompletion.ker_evalOne_eq_map I hI).symm
end VasiuICM
#print axioms VasiuICM.completion_extendedIdeal_isMaximal
#print axioms VasiuICM.completion_extendedIdeal_comap
#print axioms VasiuICM.completion_extendedIdeal_residue_kernel
