import RequestProject.Vasiu.OriginalCyclicOutgoingCrossGroundComparison
import RequestProject.Vasiu.OriginalMarkedCrossGroundBaseChange
import RequestProject.Vasiu.OriginalPrescribedCoefficientTransitionNaturality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original cyclic outgoing maps commute with ground change, with
both source/target stage coefficient maps retained. No equivariance premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [IsNoetherianRing R] [IsNoetherianRing S]
variable {i a : UnitDrinfeldLevel R} {j b : UnitDrinfeldLevel S}
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra S j)
  (F : OriginalPrescribedDrinfeldAlgebra R a) (H : OriginalPrescribedDrinfeldAlgebra S b)
  (hn : i.val = j.val) (hm : a.val = b.val)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
  (hi : i.val = d*(3*N)) (hj : j.val = d*(3*N))
  (ha : a.val = 3*N) (hb : b.val = 3*N)
local instance originalCoefficientCyclicSquareInstance1 : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalCoefficientCyclicSquareInstance2 : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian S E
local instance originalCoefficientCyclicSquareInstance3 : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance originalCoefficientCyclicSquareInstance4 : Algebra S E.carrier := outgoingSourceGroundAlgebra S E
local instance originalCoefficientCyclicSquareInstance5 : Algebra R E.carrier := originalCoefficientStageRestrictedGround R S E
local instance originalCoefficientCyclicSquareInstance6 : IsScalarTower R S E.carrier := IsScalarTower.of_algebraMap_eq' rfl

 theorem originalPrescribedCoefficientStageMap_cyclicOutgoing :
    originalPrescribedCoefficientStageMap R S D E hn ≫
      originalCyclicOutgoingMap R D d N hd hi F ha =
    originalCyclicOutgoingMap S E d N hd hj H hb ≫
      originalPrescribedCoefficientStageMap R S F H hm := by
  let MR := originalCyclicOutgoingFamily R D d N hd hi
  let MS := originalCyclicOutgoingFamily S E d N hd hj
  let phi := originalPrescribedCoefficientStageGroundAlgHom R S D E hn
  let e := originalCyclicOutgoingCrossGroundCarrierIso R S D E hn d N hd hi hj
  have he := originalCyclicOutgoingCrossGroundCarrierIso_marked R S D E hn d N hd hi hj
  have hc := classifierSpec_crossGround_baseChange R S MR MS phi e he
  have hP := classifierProjectedSection_crossGround_baseChange R S MR MS phi e he
    (originalCyclicOutgoingFirst R D d N hd hi) (originalCyclicOutgoingFirst S E d N hd hj)
    (originalCyclicOutgoingCrossGround_higherFirst R S D E hn d N hd hi hj)
  have hQ := classifierProjectedSection_crossGround_baseChange R S MR MS phi e he
    (originalCyclicOutgoingSecond R D d N hd hi) (originalCyclicOutgoingSecond S E d N hd hj)
    (originalCyclicOutgoingCrossGround_higherSecond R S D E hn d N hd hi hj)
  have ht : Spec.map (CommRingCat.ofHom (phi).toRingHom) =
      originalPrescribedCoefficientStageMap R S D E hn :=
    originalPrescribedCoefficientStageRingHom_spec R S D E hn
  rw [ht] at hc hP hQ
  have hcoeff := originalPrescribedCoefficientStageMap_spec R S F H hm
  have hr := originalCyclicOutgoingMap_spec R D d N hd hi F ha
  have hs := originalCyclicOutgoingMap_spec S E d N hd hj H hb
  apply originalPrescribed_points_ext_over R F E.carrier
    (originalPrescribedCoefficientStageMap R S D E hn ≫
      Spec.map (CommRingCat.ofHom (classifierAlgHom R MR).toRingHom))
  · rw [Category.assoc,hr.1]
    rfl
  · rw [Category.assoc,hcoeff.1,← Category.assoc,hs.1]
    exact hc
  · rw [Category.assoc,hr.2.1,Category.assoc,hcoeff.2.1,← Category.assoc,hs.2.1]
    exact hP.symm
  · rw [Category.assoc,hr.2.2,Category.assoc,hcoeff.2.2,← Category.assoc,hs.2.2]
    exact hQ.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientStageMap_cyclicOutgoing
