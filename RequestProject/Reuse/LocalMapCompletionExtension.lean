import RequestProject.Reuse.AdicCompletionRingMap
import Mathlib.RingTheory.LocalRing.RingHom.Basic

noncomputable section
namespace VasiuICM
open IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
variable (J : Ideal B) (hJ : maximalIdeal B = J) (f : A →+* B) [IsLocalHom f]

include hJ in
theorem localMap_maximal_le_comap : maximalIdeal A ≤ J.comap f := by
  intro a ha
  change f a ∈ J
  rw [← hJ]
  exact map_nonunit f a ha

variable [IsAdicComplete J B]
def localMapCompletionExtension : AdicCompletion (maximalIdeal A) A →+* B :=
  adicCompletionRingMap (maximalIdeal A) J f (localMap_maximal_le_comap J hJ f)

@[simp]
theorem localMapCompletionExtension_of (a : A) :
    localMapCompletionExtension J hJ f (AdicCompletion.of (maximalIdeal A) A a) = f a :=
  adicCompletionRingMap_of _ _ _ _ a

theorem localMapCompletionExtension_comp :
    (localMapCompletionExtension J hJ f).comp
      (algebraMap A (AdicCompletion (maximalIdeal A) A)) = f := by
  ext a
  exact localMapCompletionExtension_of J hJ f a
end VasiuICM
#print axioms VasiuICM.localMap_maximal_le_comap
#print axioms VasiuICM.localMapCompletionExtension
#print axioms VasiuICM.localMapCompletionExtension_of
#print axioms VasiuICM.localMapCompletionExtension_comp
