import RequestProject.Vasiu.OriginalCyclicOutgoingMarkedComparison
import RequestProject.Vasiu.OriginalCyclicOutgoingImageMultiplication
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeHigherImageTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual scaled higher-image readbacks for the same outgoing-family
comparison. All source coefficient equalities come from original stage maps. -/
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

theorem originalCyclicOutgoingCoefficient_higherFirst :
    ((FE).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalCyclicOutgoingFirst R E d M hd hj)).val ≫
      (originalCyclicOutgoingMarkedCarrierIso R hij hthree D E d N M hd hi hj).hom =
    ((FD).family.localMarkedLiftSection b (originalCyclicOutgoingFirst R D d N hd hi)).val := by
  have h : (FE).family.toCommGroupSchemeOver.groupObjectIsoSection
      ((FD).family.toCommGroupSchemeOver.baseChange b) ec (𝟙 _)
      ((FE).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (j.val/i.val) (originalCyclicOutgoingFirst R E d M hd hj)) =
      (FD).family.toCommGroupSchemeOver.baseChangeLiftSection b
        (schemeHomOverComp b (Category.comp_id b) (originalCyclicOutgoingFirst R D d N hd hi)) := by
    rw [originalCyclicOutgoingFirst_as_image R E d M hd hj,
      originalCyclicOutgoingImage_nsmul R E d M hd hj,
      originalCyclicOutgoingFirst_as_image R D d N hd hi]
    exact originalCyclicOutgoingCoefficientGroupIso_image R hij hthree D E d N M hd hi hj _ _
      (originalStageCyclicCoefficient_higherFirst R hij hthree D E)
  have hv := congrArg Subtype.val h
  simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! hv

theorem originalCyclicOutgoingCoefficient_higherSecond :
    ((FE).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalCyclicOutgoingSecond R E d M hd hj)).val ≫
      (originalCyclicOutgoingMarkedCarrierIso R hij hthree D E d N M hd hi hj).hom =
    ((FD).family.localMarkedLiftSection b (originalCyclicOutgoingSecond R D d N hd hi)).val := by
  have h : (FE).family.toCommGroupSchemeOver.groupObjectIsoSection
      ((FD).family.toCommGroupSchemeOver.baseChange b) ec (𝟙 _)
      ((FE).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (j.val/i.val) (originalCyclicOutgoingSecond R E d M hd hj)) =
      (FD).family.toCommGroupSchemeOver.baseChangeLiftSection b
        (schemeHomOverComp b (Category.comp_id b) (originalCyclicOutgoingSecond R D d N hd hi)) := by
    rw [originalCyclicOutgoingSecond_as_image R E d M hd hj,
      originalCyclicOutgoingImage_nsmul R E d M hd hj,
      originalCyclicOutgoingSecond_as_image R D d N hd hi]
    exact originalCyclicOutgoingCoefficientGroupIso_image R hij hthree D E d N M hd hi hj _ _
      (originalStageCyclicCoefficient_higherSecond R hij hthree D E d)
  have hv := congrArg Subtype.val h
  simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! hv

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCoefficient_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCoefficient_higherSecond
