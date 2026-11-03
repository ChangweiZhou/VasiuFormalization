import RequestProject.Reuse.CompletionLocalRingData

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (A : Type*) [CommRing A] [IsLocalRing A]
variable (r : A) (hm : maximalIdeal A = Ideal.span {r})

include hm in
theorem principalMaximal_finitelyGenerated : (maximalIdeal A).FG := by
  rw [hm]
  exact Submodule.fg_span_singleton _

def completionPrincipalLocalRing : IsLocalRing (AdicCompletion (maximalIdeal A) A) :=
  completionLocalRingData A (maximalIdeal A) (principalMaximal_finitelyGenerated A r hm)

theorem completionPrincipal_maximalIdeal :
    letI := completionPrincipalLocalRing A r hm
    maximalIdeal (AdicCompletion (maximalIdeal A) A) =
      Ideal.span {algebraMap A (AdicCompletion (maximalIdeal A) A) r} := by
  letI := completionPrincipalLocalRing A r hm
  rw [completion_maximalIdeal_eq_extended A (maximalIdeal A)
    (principalMaximal_finitelyGenerated A r hm), hm, Ideal.map_span, Set.image_singleton]

theorem completionPrincipal_hausdorff :
    letI := completionPrincipalLocalRing A r hm
    IsHausdorff (maximalIdeal (AdicCompletion (maximalIdeal A) A))
      (AdicCompletion (maximalIdeal A) A) := by
  letI := completionPrincipalLocalRing A r hm
  rw [completion_maximalIdeal_eq_extended A (maximalIdeal A)
    (principalMaximal_finitelyGenerated A r hm)]
  exact IsHausdorff.map_algebraMap_iff.mpr inferInstance
end VasiuICM
#print axioms VasiuICM.principalMaximal_finitelyGenerated
#print axioms VasiuICM.completionPrincipalLocalRing
#print axioms VasiuICM.completionPrincipal_maximalIdeal
#print axioms VasiuICM.completionPrincipal_hausdorff
