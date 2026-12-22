import RequestProject.Vasiu.OriginalCyclicOutgoingCoefficientImages
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeDegreeSecondTransition
import RequestProject.Vasiu.OriginalCyclicOutgoingGroundTransition
import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Produced marked-family comparison at two actual source stages. Every
marking equality is obtained from the original transition and SAME quotient
image readbacks; no marked comparison is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic AbelianSchemeCore
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M]
  (hd : 2 ≤ d) (hi : i.val = d*(3*N)) (hj : j.val = d*(3*M))
local instance : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local notation "τ" => AlgHom.toRingHom (originalPrescribedDrinfeldTransition R hij hthree D E)
local notation "b" => Spec.map (CommRingCat.ofHom τ)
local notation "FD" => originalCyclicOutgoingFamily R D d N hd hi
local notation "FE" => originalCyclicOutgoingFamily R E d M hd hj
local notation "ec" => originalCyclicOutgoingCoefficientGroupIso R hij hthree D E d N M hd hi hj

def originalCyclicOutgoingMarkedCarrierIso :
    (FE).family.carrier ≅ ((FD).baseChange τ).family.carrier :=
  (FE).family.toCommGroupSchemeOver.groupObjectIsoCarrier
    ((FD).family.toCommGroupSchemeOver.baseChange b) ec

theorem originalCyclicOutgoingCoefficient_markedFirst :
    (FE).family.toCommGroupSchemeOver.groupObjectIsoSection
      ((FD).family.toCommGroupSchemeOver.baseChange b) ec (𝟙 _) (FE).first =
      ((FD).baseChange τ).first := by
  change (FE).family.toCommGroupSchemeOver.groupObjectIsoSection _ ec (𝟙 _) (FE).first =
    (FD).family.toCommGroupSchemeOver.baseChangeLiftSection b
      (schemeHomOverComp b (Category.comp_id b) (FD).first)
  rw [originalCyclicOutgoingMarkedFirst_as_image R E d M hd hj,
    originalCyclicOutgoingMarkedFirst_as_image R D d N hd hi]
  exact originalCyclicOutgoingCoefficientGroupIso_image R hij hthree D E d N M hd hi hj _ _
    (originalStageCyclicCoefficient_lowerThreeFirst R hij hthree D E d N M
      (lt_of_lt_of_le (by decide : 0 < 2) hd) hi hj)

theorem originalCyclicOutgoingCoefficient_markedSecond :
    (FE).family.toCommGroupSchemeOver.groupObjectIsoSection
      ((FD).family.toCommGroupSchemeOver.baseChange b) ec (𝟙 _) (FE).second =
      ((FD).baseChange τ).second := by
  change (FE).family.toCommGroupSchemeOver.groupObjectIsoSection _ ec (𝟙 _) (FE).second =
    (FD).family.toCommGroupSchemeOver.baseChangeLiftSection b
      (schemeHomOverComp b (Category.comp_id b) (FD).second)
  rw [originalCyclicOutgoingMarkedSecond_as_image R E d M hd hj,
    originalCyclicOutgoingMarkedSecond_as_image R D d N hd hi]
  exact originalCyclicOutgoingCoefficientGroupIso_image R hij hthree D E d N M hd hi hj _ _
    (originalStageCyclicCoefficient_degreeLowerSecond R hij hthree D E d N M
      (lt_of_lt_of_le (by decide : 0 < 2) hd) hi hj)

theorem originalCyclicOutgoingMarkedCarrierIso_spec :
    OriginalMarkedCarrierComparison (FE).family ((FD).baseChange τ).family
      (FE).first (FE).second ((FD).baseChange τ).first ((FD).baseChange τ).second
      (originalCyclicOutgoingMarkedCarrierIso R hij hthree D E d N M hd hi hj) := by
  refine ⟨originalCyclicOutgoingCoefficientGroupIso_over R hij hthree D E d N M hd hi hj,
    originalCyclicOutgoingCoefficientGroupIso_origin R hij hthree D E d N M hd hi hj,?_,?_⟩
  · have h := congrArg Subtype.val (originalCyclicOutgoingCoefficient_markedFirst R hij hthree D E d N M hd hi hj)
    simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! h
  · have h := congrArg Subtype.val (originalCyclicOutgoingCoefficient_markedSecond R hij hthree D E d N M hd hi hj)
    simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMarkedCarrierIso_spec
