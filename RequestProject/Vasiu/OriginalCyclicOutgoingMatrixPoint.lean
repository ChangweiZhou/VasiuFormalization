import RequestProject.Vasiu.OriginalCyclicOutgoingNativeInput
import RequestProject.Vasiu.OriginalClassifierPointMatrixCoefficient
import RequestProject.Vasiu.OriginalClassifierPointMatrixReadbacks
import RequestProject.Vasiu.OriginalPrescribedStageMatrixAlgebra

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual Out followed by an arbitrary original matrix stage map:
new classifier coefficient and both ordered higher columns are produced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {i j : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance outgoingMatrixPointGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val = d*(3*N))
variable (E : OriginalPrescribedDrinfeldAlgebra R i) (hi : i.val = 3*N)
local instance outgoingMatrixPointGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E

variable (hthree : 3 ∣ i.val) (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
local instance outgoingMatrixLevel : NeZero i.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) i.two_le)⟩
local notation "M0" => originalCyclicOutgoingFamily R D d N hd hj
local notation "U0" => originalCyclicOutgoingFirst R D d N hd hj
local notation "V0" => originalCyclicOutgoingSecond R D d N hd hj
local notation "C3" => Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) C
local notation "MC" => OriginalMarkedFamily.matrix M0 C3
local notation "G0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family M0)

def originalCyclicOutgoingMatrixAlgebra : E.carrier →ₐ[R] D.carrier :=
  (originalCyclicOutgoingAlgebra R D d N hd hj E hi).comp (originalStageMatrixAlgebra R E hthree C)

theorem originalCyclicOutgoingMatrixAlgebra_spec :
    Spec.map (CommRingCat.ofHom (originalCyclicOutgoingMatrixAlgebra R D d N hd hj E hi hthree C).toRingHom) =
      originalCyclicOutgoingMap R D d N hd hj E hi ≫ originalStageMatrixMap R E hthree C := by
  rw [originalCyclicOutgoingMatrixAlgebra, nativeAlgHomSpec_comp,
    originalCyclicOutgoingAlgebra_spec, originalStageMatrixAlgebra_spec]

theorem originalCyclicOutgoingMatrix_spec :
    (originalCyclicOutgoingMap R D d N hd hj E hi ≫ originalStageMatrixMap R E hthree C) ≫ E.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R MC).toRingHom) ∧
    (originalCyclicOutgoingMap R D d N hd hj E hi ≫ originalStageMatrixMap R E hthree C) ≫ E.first.val =
      (classifierProjectedSection R MC ((G0).matrixFirstSection (𝟙 _) U0 V0 C.val)).val ∧
    (originalCyclicOutgoingMap R D d N hd hj E hi ≫ originalStageMatrixMap R E hthree C) ≫ E.second.val =
      (classifierProjectedSection R MC ((G0).matrixSecondSection (𝟙 _) U0 V0 C.val)).val := by
  let φ := originalCyclicOutgoingAlgebra R D d N hd hj E hi
  let M := originalCyclicOutgoingFamily R D d N hd hj
  have hc : Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageCoefficientMap R E := by
    simp only [φ, originalCyclicOutgoingAlgebra_spec]
    exact (originalCyclicOutgoingMap_spec R D d N hd hj E hi).1.symm.trans
      (congrArg (fun a => originalCyclicOutgoingMap R D d N hd hj E hi ≫ a) E.baseMap_eq_spec)
  have hP : (classifierProjectedSection R M (originalCyclicOutgoingFirst R D d N hd hj)).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ E.first.val := by
    simp only [φ, originalCyclicOutgoingAlgebra_spec]
    exact (originalCyclicOutgoingMap_spec R D d N hd hj E hi).2.1.symm
  have hQ : (classifierProjectedSection R M (originalCyclicOutgoingSecond R D d N hd hj)).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ E.second.val := by
    simp only [φ, originalCyclicOutgoingAlgebra_spec]
    exact (originalCyclicOutgoingMap_spec R D d N hd hj E hi).2.2.symm
  have h0 := classifierPoint_matrix_coefficient R E M φ hc hthree C
  have h1 := classifierPoint_matrix_first R E M φ hc hthree C _ _ hP hQ
  have h2 := classifierPoint_matrix_second R E M φ hc hthree C _ _ hP hQ
  simp only [φ, originalCyclicOutgoingAlgebra_spec] at h0 h1 h2
  exact ⟨h0,h1,h2⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMatrixAlgebra_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMatrix_spec
