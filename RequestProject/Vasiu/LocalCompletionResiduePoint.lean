import RequestProject.Vasiu.SurjectiveFieldKernelMaximal
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! A genuine closed point of the maximal-ideal completion over the
original local closed point. No local/noetherian assertion for the whole
completion is assumed. -/
noncomputable section
universe u
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B]

abbrev LocalMaximalCompletion := AdicCompletion (IsLocalRing.maximalIdeal B) B

def localCompletionResidueMap : LocalMaximalCompletion B →+* (B ⧸ IsLocalRing.maximalIdeal B) :=
  (AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal B)).toRingHom

def localCompletionResiduePoint : Ideal (LocalMaximalCompletion B) :=
  RingHom.ker (localCompletionResidueMap B)

instance localCompletionResiduePoint_isMaximal : (localCompletionResiduePoint B).IsMaximal := by
  letI : Field (B ⧸ IsLocalRing.maximalIdeal B) := Ideal.Quotient.field _
  exact surjectiveFieldKernel_isMaximal (localCompletionResidueMap B)
    (AdicCompletion.evalOneₐ_surjective (IsLocalRing.maximalIdeal B))

instance localCompletionResiduePoint_isPrime : (localCompletionResiduePoint B).IsPrime :=
  (localCompletionResiduePoint_isMaximal B).isPrime

theorem localCompletionResiduePoint_comap :
    (localCompletionResiduePoint B).comap (algebraMap B (LocalMaximalCompletion B)) =
      IsLocalRing.maximalIdeal B := by
  ext x
  change AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal B)
    (algebraMap B (LocalMaximalCompletion B) x) = 0 ↔ x ∈ IsLocalRing.maximalIdeal B
  rw [AlgHom.commutes]
  exact Ideal.Quotient.eq_zero_iff_mem

abbrev LocalCompletionPointRing := Localization.AtPrime (localCompletionResiduePoint B)

theorem localCompletionPointRing_maximalIdeal_comap :
    (IsLocalRing.maximalIdeal (LocalCompletionPointRing B)).comap
      (algebraMap B (LocalCompletionPointRing B)) = IsLocalRing.maximalIdeal B := by
  rw [IsScalarTower.algebraMap_eq B (LocalMaximalCompletion B) (LocalCompletionPointRing B),
    ← Ideal.comap_comap, ← Ideal.under_def (A := LocalMaximalCompletion B),
    Localization.AtPrime.under_maximalIdeal, localCompletionResiduePoint_comap]

instance localCompletionPointRing_isLocalHom :
    IsLocalHom (algebraMap B (LocalCompletionPointRing B)) := by
  refine ⟨fun x hx => ?_⟩
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hxm
  have hm : algebraMap B (LocalCompletionPointRing B) x ∈
      IsLocalRing.maximalIdeal (LocalCompletionPointRing B) := by
    change x ∈ (IsLocalRing.maximalIdeal (LocalCompletionPointRing B)).comap
      (algebraMap B (LocalCompletionPointRing B))
    rw [localCompletionPointRing_maximalIdeal_comap]
    exact hxm
  exact (IsLocalRing.notMem_maximalIdeal.mpr hx) hm

end VasiuICM
#print axioms VasiuICM.localCompletionResiduePoint_comap
#print axioms VasiuICM.localCompletionPointRing_isLocalHom
