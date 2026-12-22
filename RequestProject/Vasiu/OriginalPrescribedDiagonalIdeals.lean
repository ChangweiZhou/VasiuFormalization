import RequestProject.Vasiu.OriginalPrescribedLimitRingRepresentatives
import Mathlib.RingTheory.Kaehler.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite-stage diagonal relations in the SAME literal limit tensor square.
Their directed union is the actual multiplication kernel, using genuine
colimit representatives. No flat-diagonal premise is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

instance originalPrescribedLevelLimitAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier
      (originalPrescribedDrinfeldLimitRing R) :=
  (originalPrescribedLevelToLimitRing R i).toAlgebra

abbrev OriginalPrescribedDiagonalRing (i : ThreeDivisibleUnitDrinfeldLevel R) :=
  (originalPrescribedDrinfeldLimitRing R) ⊗[
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier]
    (originalPrescribedDrinfeldLimitRing R)

def originalPrescribedDiagonalRelation (i : ThreeDivisibleUnitDrinfeldLevel R)
    (b : originalPrescribedDrinfeldLimitRing R) : OriginalPrescribedDiagonalRing R i :=
  (1 : originalPrescribedDrinfeldLimitRing R) ⊗ₜ b - b ⊗ₜ (1 : originalPrescribedDrinfeldLimitRing R)

def originalPrescribedDiagonalStageIdeal (i j : ThreeDivisibleUnitDrinfeldLevel R) :
    Ideal (OriginalPrescribedDiagonalRing R i) :=
  Ideal.span (Set.range fun a => originalPrescribedDiagonalRelation R i
    (originalPrescribedLevelToLimitRing R j a))

theorem originalPrescribedDiagonalStageIdeal_mono (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Monotone (originalPrescribedDiagonalStageIdeal R i) := by
  intro j k hjk
  apply Ideal.span_mono
  rintro x ⟨a,rfl⟩
  refine ⟨(originalPrescribedDrinfeldRingDiagram R).map (homOfLE hjk) a,?_⟩
  exact congrArg (originalPrescribedDiagonalRelation R i)
    (originalPrescribedLevelToLimitRing_transition R hjk a)

theorem originalPrescribedDiagonalStageIdeal_le_kernel (i j : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedDiagonalStageIdeal R i j ≤
      KaehlerDifferential.ideal
        (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier
        (originalPrescribedDrinfeldLimitRing R) := by
  apply Ideal.span_le.mpr
  rintro x ⟨a,rfl⟩
  exact KaehlerDifferential.one_smul_sub_smul_one_mem_ideal _ _

theorem originalPrescribedDiagonalStageIdeal_iSup (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (⨆ j, originalPrescribedDiagonalStageIdeal R i j) =
      KaehlerDifferential.ideal
        (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier
        (originalPrescribedDrinfeldLimitRing R) := by
  apply le_antisymm
  · exact iSup_le (originalPrescribedDiagonalStageIdeal_le_kernel R i)
  · rw [← KaehlerDifferential.span_range_eq_ideal]
    apply Ideal.span_le.mpr
    rintro x ⟨b,rfl⟩
    obtain ⟨j,a,ha⟩ := originalPrescribedLimitRing_exists_representative R b
    rw [← ha]
    exact (le_iSup (originalPrescribedDiagonalStageIdeal R i) j)
      (Ideal.subset_span ⟨a,rfl⟩)

theorem originalPrescribedDiagonal_kernel_eventually
    (i j : ThreeDivisibleUnitDrinfeldLevel R) (z : OriginalPrescribedDiagonalRing R i)
    (hz : (Algebra.TensorProduct.lmul'
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) z = 0) :
    ∃ k, j ≤ k ∧ z ∈ originalPrescribedDiagonalStageIdeal R i k := by
  have hm : z ∈ ⨆ k, originalPrescribedDiagonalStageIdeal R i k := by
    rw [originalPrescribedDiagonalStageIdeal_iSup]
    exact hz
  obtain ⟨k,hk⟩ := (Submodule.mem_iSup_of_directed
    (originalPrescribedDiagonalStageIdeal R i)
    (originalPrescribedDiagonalStageIdeal_mono R i).directed_le).mp hm
  obtain ⟨l,hjl,hkl⟩ := exists_ge_ge j k
  exact ⟨l,hjl,originalPrescribedDiagonalStageIdeal_mono R i hkl hk⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDiagonalStageIdeal_iSup
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDiagonal_kernel_eventually
