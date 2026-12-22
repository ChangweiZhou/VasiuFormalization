import RequestProject.Vasiu.OriginalPrescribedDiagonalIdeals
import Mathlib.RingTheory.Ideal.Quotient.Operations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual fixed-scalar quotient system of finite-stage diagonal relations.
Its maps to the original limit ring are jointly surjective and have the native
filtered-colimit eventual-zero property. Stage flatness is not assumed or claimed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

instance originalPrescribedDiagonalLimitAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (OriginalPrescribedDiagonalRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  (Algebra.TensorProduct.lmul'
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier).toRingHom.toAlgebra

abbrev OriginalPrescribedDiagonalStageRing (i j : ThreeDivisibleUnitDrinfeldLevel R) :=
  OriginalPrescribedDiagonalRing R i ⧸ originalPrescribedDiagonalStageIdeal R i j

def originalPrescribedDiagonalStageMap (i j : ThreeDivisibleUnitDrinfeldLevel R) :
    OriginalPrescribedDiagonalStageRing R i j →ₐ[OriginalPrescribedDiagonalRing R i]
      originalPrescribedDrinfeldLimitRing R where
  __ := Ideal.Quotient.lift (originalPrescribedDiagonalStageIdeal R i j)
    (Algebra.TensorProduct.lmul'
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier).toRingHom
    (fun z hz => originalPrescribedDiagonalStageIdeal_le_kernel R i j hz)
  commutes' _ := rfl

theorem originalPrescribedDiagonalStageMap_mk (i j : ThreeDivisibleUnitDrinfeldLevel R)
    (z : OriginalPrescribedDiagonalRing R i) :
    originalPrescribedDiagonalStageMap R i j
      (Ideal.Quotient.mk (originalPrescribedDiagonalStageIdeal R i j) z) =
      (Algebra.TensorProduct.lmul'
        (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) z := rfl

def originalPrescribedDiagonalStageTransition (i : ThreeDivisibleUnitDrinfeldLevel R)
    {j k : ThreeDivisibleUnitDrinfeldLevel R} (h : j ≤ k) :
    OriginalPrescribedDiagonalStageRing R i j →ₐ[OriginalPrescribedDiagonalRing R i]
      OriginalPrescribedDiagonalStageRing R i k :=
  Ideal.Quotient.factorₐ (OriginalPrescribedDiagonalRing R i)
    (originalPrescribedDiagonalStageIdeal_mono R i h)

theorem originalPrescribedDiagonalStageMap_compat (i : ThreeDivisibleUnitDrinfeldLevel R)
    {j k : ThreeDivisibleUnitDrinfeldLevel R} (h : j ≤ k)
    (z : OriginalPrescribedDiagonalStageRing R i j) :
    originalPrescribedDiagonalStageMap R i k (originalPrescribedDiagonalStageTransition R i h z) =
      originalPrescribedDiagonalStageMap R i j z := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem originalPrescribedDiagonalStageMap_surjective (i j : ThreeDivisibleUnitDrinfeldLevel R) :
    Function.Surjective (originalPrescribedDiagonalStageMap R i j) := by
  intro b
  refine ⟨Ideal.Quotient.mk (originalPrescribedDiagonalStageIdeal R i j) (1 ⊗ₜ b),?_⟩
  rw [originalPrescribedDiagonalStageMap_mk]
  simp

theorem originalPrescribedDiagonalStageMap_eventually_zero
    (i j : ThreeDivisibleUnitDrinfeldLevel R)
    (z : OriginalPrescribedDiagonalStageRing R i j)
    (hz : originalPrescribedDiagonalStageMap R i j z = 0) :
    ∃ k, ∃ h : j ≤ k, originalPrescribedDiagonalStageTransition R i h z = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [originalPrescribedDiagonalStageMap_mk] at hz
  obtain ⟨k,hjk,hk⟩ := originalPrescribedDiagonal_kernel_eventually R i j a hz
  refine ⟨k,hjk,?_⟩
  change Ideal.Quotient.mk (originalPrescribedDiagonalStageIdeal R i k) a = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hk

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDiagonalStageMap_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDiagonalStageMap_surjective
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDiagonalStageMap_eventually_zero
