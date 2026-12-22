import RequestProject.Vasiu.OriginalClassifierPointHigherMarkedComparison
import RequestProject.Vasiu.NativeCyclicHigherCoefficientMarkedComparison
import RequestProject.Vasiu.NativeCyclicHigherCoefficientHigherComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact classifier-model coefficient quotient comparison. Dependent curve
and section transport is proved while the classifier family remains symbolic,
not kernel-reduced at a large concrete nested stage. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
variable (E : OriginalPrescribedDrinfeldAlgebra R i) [IsNoetherianRing E.carrier]
variable {T : Type} [CommRing T] [IsNoetherianRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (f : E.carrier →+* T)
variable (hc : Spec.map (CommRingCat.ofHom f) ≫ E.baseMap =
  Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom))
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : E.carrier))
variable (P Q : SchemeHomOver E.baseMap (universalAbelianScheme R).hom)
variable (U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom)
variable (hP : Spec.map (CommRingCat.ofHom f) ≫ P.val = (classifierProjectedSection R M U).val)
variable (hQ : Spec.map (CommRingCat.ofHom f) ≫ Q.val = (classifierProjectedSection R M V).val)
variable (hb : (projectiveCommGroupScheme (originalStageNativeCurve R E)).IsDrinfeldBasisOver
  (d*(3*N)) (𝟙 _) (originalStageNativeSection R E P) (originalStageNativeSection R E Q))
variable (hbM : M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) U V)
local notation "huT" => cyclicCoefficient_level_unit f (d*(3*N)) hu
local notation "F0" => nativeCyclicHigherMarkedFamily (originalStageNativeCurve R E) d N hd hu
  (originalStageNativeSection R E P) (originalStageNativeSection R E Q) hb
local notation "FT" => classifierNativeHigherFamily R M d N hd huT U V hbM

theorem classifierPointHigherCoefficient_higherFirst :
    (nativeCyclicHigherMarkedFirst (classifierNativeCurve R M) d N hd huT
      (classifierNativeSection R M U) (classifierNativeSection R M V)
      (classifierNativeHigher_basis R M d N U V hbM)).val ≫
      (classifierPointHigherCoefficientCarrierIso R E M f hc d N hd hu P Q U V hP hQ hb hbM).hom =
    ((F0).family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom f))
      (nativeCyclicHigherMarkedFirst (originalStageNativeCurve R E) d N hd hu
        (originalStageNativeSection R E P) (originalStageNativeSection R E Q) hb)).val := by
  have h := congrArg Subtype.val (nativeCyclicHigherCoefficient_higherFirst (originalStageNativeCurve R E) f
    (classifierNativeCurve R M) (classifierPoint_nativeCurve R E M f hc) d N hd hu
    (originalStageNativeSection R E P) (originalStageNativeSection R E Q)
    (classifierNativeSection R M U) (classifierNativeSection R M V)
    (classifierPointNativeCoefficientSection_eq R E M f hc P U hP)
    (classifierPointNativeCoefficientSection_eq R E M f hc Q V hQ) hb
    (classifierNativeHigher_basis R M d N U V hbM))
  simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! h

theorem classifierPointHigherCoefficient_higherSecond :
    (nativeCyclicHigherMarkedSecond (classifierNativeCurve R M) d N hd huT
      (classifierNativeSection R M U) (classifierNativeSection R M V)
      (classifierNativeHigher_basis R M d N U V hbM)).val ≫
      (classifierPointHigherCoefficientCarrierIso R E M f hc d N hd hu P Q U V hP hQ hb hbM).hom =
    ((F0).family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom f))
      (nativeCyclicHigherMarkedSecond (originalStageNativeCurve R E) d N hd hu
        (originalStageNativeSection R E P) (originalStageNativeSection R E Q) hb)).val := by
  have h := congrArg Subtype.val (nativeCyclicHigherCoefficient_higherSecond (originalStageNativeCurve R E) f
    (classifierNativeCurve R M) (classifierPoint_nativeCurve R E M f hc) d N hd hu
    (originalStageNativeSection R E P) (originalStageNativeSection R E Q)
    (classifierNativeSection R M U) (classifierNativeSection R M V)
    (classifierPointNativeCoefficientSection_eq R E M f hc P U hP)
    (classifierPointNativeCoefficientSection_eq R E M f hc Q V hQ) hb
    (classifierNativeHigher_basis R M d N U V hbM))
  simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPointHigherCoefficient_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPointHigherCoefficient_higherSecond
