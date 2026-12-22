import RequestProject.Vasiu.OriginalCyclicOutgoingCoefficientGroupIso
import RequestProject.Vasiu.OriginalCyclicOutgoingImageSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Arbitrary source-image readback for the actual original outgoing-family
coefficient comparison. Actual stage arithmetic supplies hA for lower-three
and higher markings; no marked-family comparison is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M]
  (hd : 2 ≤ d) (hi : i.val = d*(3*N)) (hj : j.val = d*(3*M))
local instance originalCyclicImagesNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalCyclicImagesNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local notation "τ" => AlgHom.toRingHom (originalPrescribedDrinfeldTransition R hij hthree D E)
local notation "b" => Spec.map (CommRingCat.ofHom τ)
local notation "WD" => originalStageNativeCurve R D
local notation "WE" => originalStageNativeCurve R E
local notation "FD" => originalCyclicOutgoingFamily R D d N hd hi
local notation "FE" => originalCyclicOutgoingFamily R E d M hd hj
local notation "hcurve" => originalStageNativeCurve_transition R hij hthree D E

theorem originalCyclicOutgoingCoefficientGroupIso_image
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier))) (projectiveCommGroupScheme WD).hom)
    (A' : SchemeHomOver (𝟙 (Spec (CommRingCat.of E.carrier))) (projectiveCommGroupScheme WE).hom)
    (hA : nativeCurveIdentitySectionEquiv ((WD).map τ) WE hcurve
      (cyclicCoefficientSection WD τ A) = A') :
    (FE).family.toCommGroupSchemeOver.groupObjectIsoSection
      ((FD).family.toCommGroupSchemeOver.baseChange b)
      (originalCyclicOutgoingCoefficientGroupIso R hij hthree D E d N M hd hi hj)
      (𝟙 _) (originalCyclicOutgoingImage R E d M hd hj A') =
    (FD).family.toCommGroupSchemeOver.baseChangeLiftSection b
      (schemeHomOverComp b (Category.comp_id b)
        (originalCyclicOutgoingImage R D d N hd hi A)) :=
  nativeCyclicQuotientCoefficientCurveEqGroupIso_sectionImage WD τ WE hcurve d
    (originalCyclicKernelUnit R D d N hi)
    (originalCyclicKernelFirst R D N) (originalCyclicKernelSecond R D N)
    (originalCyclicKernelFirst R E M) (originalCyclicKernelSecond R E M)
    (originalStageCyclicCoefficient_nestedKernelFirst R hij hthree D E d N M
      (lt_of_lt_of_le (by decide : 0 < 2) hd) hi hj)
    (originalStageCyclicCoefficient_nestedKernelSecond R hij hthree D E d N M
      (lt_of_lt_of_le (by decide : 0 < 2) hd) hi hj)
    hd (originalCyclicKernelBasis R D d N hd hi) (originalCyclicKernelBasis R E d M hd hj)
    A A' hA

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingCoefficientGroupIso_image
