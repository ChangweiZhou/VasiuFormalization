import RequestProject.Vasiu.OriginalClassifierPointSwapReadbacks
import RequestProject.Vasiu.OriginalPrescribedStageSwapAlgebra

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual outgoing point followed by S, over the unchanged ground ring.
Its new coefficient and both higher labels are produced from the SAME first quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {i j : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance outgoingSwapGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val = d*(3*N))
variable (E : OriginalPrescribedDrinfeldAlgebra R i) (hi : i.val = 3*N)
local instance outgoingSwapGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E

theorem originalCyclicOutgoingMap_nativeGround :
    originalCyclicOutgoingMap R D d N hd hj E hi ≫
      Spec.map (CommRingCat.ofHom (algebraMap R E.carrier)) =
      Spec.map (CommRingCat.ofHom (algebraMap R D.carrier)) := by
  have h := originalCyclicOutgoingMap_ground R D d N hd hj E hi
  rw [E.baseMap_eq_spec,D.baseMap_eq_spec,← Spec.map_comp,← Spec.map_comp] at h
  exact h

def originalCyclicOutgoingAlgebra : E.carrier →ₐ[R] D.carrier :=
  specOverNativeAlgHom (originalCyclicOutgoingMap R D d N hd hj E hi)
    (originalCyclicOutgoingMap_nativeGround R D d N hd hj E hi)

theorem originalCyclicOutgoingAlgebra_spec :
    Spec.map (CommRingCat.ofHom (originalCyclicOutgoingAlgebra R D d N hd hj E hi).toRingHom) =
      originalCyclicOutgoingMap R D d N hd hj E hi := specOverNativeAlgHom_spec _ _

def originalCyclicOutgoingSwapAlgebra : E.carrier →ₐ[R] D.carrier :=
  (originalCyclicOutgoingAlgebra R D d N hd hj E hi).comp (originalStageSwapAlgebra R E)

theorem originalCyclicOutgoingSwapAlgebra_spec :
    Spec.map (CommRingCat.ofHom (originalCyclicOutgoingSwapAlgebra R D d N hd hj E hi).toRingHom) =
      originalCyclicOutgoingMap R D d N hd hj E hi ≫ originalStageSwapMap R E := by
  rw [originalCyclicOutgoingSwapAlgebra,nativeAlgHomSpec_comp,
    originalCyclicOutgoingAlgebra_spec,originalStageSwapAlgebra_spec]

theorem originalCyclicOutgoingSwap_spec :
    (originalCyclicOutgoingMap R D d N hd hj E hi ≫ originalStageSwapMap R E) ≫ E.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (originalCyclicOutgoingFamily R D d N hd hj).swap).toRingHom) ∧
    (originalCyclicOutgoingMap R D d N hd hj E hi ≫ originalStageSwapMap R E) ≫ E.first.val =
      (classifierProjectedSection R (originalCyclicOutgoingFamily R D d N hd hj).swap
        (originalCyclicOutgoingSecond R D d N hd hj)).val ∧
    (originalCyclicOutgoingMap R D d N hd hj E hi ≫ originalStageSwapMap R E) ≫ E.second.val =
      (classifierProjectedSection R (originalCyclicOutgoingFamily R D d N hd hj).swap
        (originalCyclicOutgoingFirst R D d N hd hj)).val := by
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
  have h0 := classifierPoint_swap_coefficient R E M φ hc
  have h1 := classifierPoint_swap_first R E M φ hc _ hQ
  have h2 := classifierPoint_swap_second R E M φ hc _ hP
  simp only [φ, originalCyclicOutgoingAlgebra_spec] at h0 h1 h2
  exact ⟨h0,h1,h2⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingSwapAlgebra_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingSwap_spec
