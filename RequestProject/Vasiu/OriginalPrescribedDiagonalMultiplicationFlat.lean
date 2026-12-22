import RequestProject.Vasiu.OriginalPrescribedDiagonalStageFlat
import RequestProject.Foundations.DirectedSystemFlatness

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The native multiplication map of the SAME original limit tensor square
is flat. Its fixed-scalar diagonal quotient system has actual flat stages,
actual representatives, and actual eventual-zero witnesses. No WeaklyEtale
or diagonal-flatness premise is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedDiagonal_multiplication_flat
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Module.Flat (OriginalPrescribedDiagonalRing R i) (originalPrescribedDrinfeldLimitRing R) := by
  let J := {j : ThreeDivisibleUnitDrinfeldLevel R // i ≤ j}
  letI : Nonempty J := ⟨⟨i,le_rfl⟩⟩
  letI : IsDirected J (· ≤ ·) :=
    ⟨fun j k => by
      obtain ⟨l,hjl,hkl⟩ := exists_ge_ge j.val k.val
      exact ⟨⟨l,j.property.trans hjl⟩,hjl,hkl⟩⟩
  let C (j : J) := OriginalPrescribedDiagonalStageRing R i j.val
  let g (j : J) := (originalPrescribedDiagonalStageMap R i j.val).toLinearMap
  let t (j k : J) (h : j ≤ k) := (originalPrescribedDiagonalStageTransition R i h).toLinearMap
  letI (j : J) : Module.Flat (OriginalPrescribedDiagonalRing R i) (C j) :=
    originalPrescribedDiagonalStageRing_flat R i j.val j.property
  apply Module.Flat.of_directedSystem C g t
  · intro j k h z
    exact originalPrescribedDiagonalStageMap_compat R i h z
  · intro b
    obtain ⟨a,ha⟩ := originalPrescribedDiagonalStageMap_surjective R i i b
    exact ⟨⟨i,le_rfl⟩,a,ha⟩
  · intro j z hz
    obtain ⟨k,hjk,hk⟩ := originalPrescribedDiagonalStageMap_eventually_zero R i j.val z hz
    exact ⟨⟨k,j.property.trans hjk⟩,hjk,hk⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDiagonal_multiplication_flat
