import RequestProject.Vasiu.OriginalClassifierPointHigherHigherComparison
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection
import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Direct specialization of the SAME original cyclic stage map at an actual
original classifier point. All three readbacks are produced on its exact
classifier-native higher quotient; no middle-word surrogate is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily AbelianSchemeCore
variable {i j : UnitDrinfeldLevel ℚ}
variable (D : OriginalPrescribedDrinfeldAlgebra ℚ j) (E : OriginalPrescribedDrinfeldAlgebra ℚ i)
local instance rationalOutgoingPointNoethD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian ℚ D
local instance rationalOutgoingPointGroundD : Algebra ℚ D.carrier := outgoingSourceGroundAlgebra ℚ D
variable (M : OriginalMarkedFamily ℂ) (φ : D.carrier →ₐ[ℚ] ℂ)
variable (hc : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.baseMap =
  Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ M).toRingHom))
variable (U V : SchemeHomOver (𝟙 (Spec (.of ℂ))) M.family.hom)
variable (hU : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.first.val =
  (classifierProjectedSection ℚ M U).val)
variable (hV : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.second.val =
  (classifierProjectedSection ℚ M V).val)
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val=d*(3*N)) (hi : i.val=3*N)
variable (hbM : M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) U V)
local notation "huD" => originalStageNative_cyclicUpper_isUnit ℚ D d N hj
local notation "hbD" => originalStageNative_cyclicUpper_basis ℚ D d N hj
local notation "huT" => cyclicCoefficient_level_unit φ.toRingHom (d*(3*N)) huD
local notation "F0" => originalCyclicOutgoingFamily ℚ D d N hd hj
local notation "FT" => classifierNativeHigherFamily ℚ M d N hd huT U V hbM
local notation "UT" => nativeCyclicHigherMarkedFirst (classifierNativeCurve ℚ M) d N hd huT
  (classifierNativeSection ℚ M U) (classifierNativeSection ℚ M V)
  (classifierNativeHigher_basis ℚ M d N U V hbM)
local notation "VT" => nativeCyclicHigherMarkedSecond (classifierNativeCurve ℚ M) d N hd huT
  (classifierNativeSection ℚ M U) (classifierNativeSection ℚ M V)
  (classifierNativeHigher_basis ℚ M d N U V hbM)

include hc hU hV in
theorem originalRationalClassifierPoint_outgoing_spec :
    let s := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalCyclicOutgoingMap ℚ D d N hd hj E hi
    s ≫ E.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ (FT)).toRingHom) ∧
    s ≫ E.first.val = (classifierProjectedSection ℚ (FT) (UT)).val ∧
    s ≫ E.second.val = (classifierProjectedSection ℚ (FT) (VT)).val := by
  let e := classifierPointHigherCoefficientCarrierIso ℚ D M φ.toRingHom hc d N hd huD
    D.first D.second U V hU hV hbD hbM
  have he := classifierPointHigherCoefficientCarrierIso_spec ℚ D M φ.toRingHom hc d N hd huD
    D.first D.second U V hU hV hbD hbM
  have hc' := ((classifierAlgHom_eq_iff ℚ (FT) ((F0).baseChange φ.toRingHom)).2 ⟨e,he⟩).trans
    (classifierAlgHom_baseChange ℚ (F0) φ)
  have hfirst := classifierPointHigherCoefficient_higherFirst ℚ D M φ.toRingHom hc d N hd huD
    D.first D.second U V hU hV hbD hbM
  have hsecond := classifierPointHigherCoefficient_higherSecond ℚ D M φ.toRingHom hc d N hd huD
    D.first D.second U V hU hV hbD hbM
  have hp := (classifierProjectedSection_markedIso ℚ (FT) ((F0).baseChange φ.toRingHom) e he
    (UT) ((F0).family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (originalCyclicOutgoingFirst ℚ D d N hd hj)) hfirst).trans
      (classifierProjectedSection_baseChange ℚ (F0) φ (originalCyclicOutgoingFirst ℚ D d N hd hj))
  have hq := (classifierProjectedSection_markedIso ℚ (FT) ((F0).baseChange φ.toRingHom) e he
    (VT) ((F0).family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (originalCyclicOutgoingSecond ℚ D d N hd hj)) hsecond).trans
      (classifierProjectedSection_baseChange ℚ (F0) φ (originalCyclicOutgoingSecond ℚ D d N hd hj))
  dsimp only
  constructor
  · rw [Category.assoc,(originalCyclicOutgoingMap_spec ℚ D d N hd hj E hi).1,hc',nativeAlgHomSpec_comp]
    rfl
  constructor
  · rw [Category.assoc,(originalCyclicOutgoingMap_spec ℚ D d N hd hj E hi).2.1]
    exact hp.symm
  · rw [Category.assoc,(originalCyclicOutgoingMap_spec ℚ D d N hd hj E hi).2.2]
    exact hq.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalRationalClassifierPoint_outgoing_spec
