import RequestProject.Vasiu.IntrinsicOriginalAbelianMarkedDVRModel
import RequestProject.Vasiu.UniversalPrescribedLimitMarkedGroupComparison
import RequestProject.Vasiu.OriginalMarkedIntegralClassifierExtension

/-! The integral coefficient map is PRODUCED from the original limit point.
Its good DVR model and full integral three-marking are obtained from the actual
all-level bases, then the fixed-ground classifier supplies the coefficient map.
No model, marking extension, or classifying map is an extra input. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R0 R K : Type) [CommRing R0] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Algebra R0 R] [Algebra R0 K] [IsScalarTower R0 R K]

theorem prescribedLimitPoint_exists_integralCoefficient
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R0)
    (hground : (h ≫ prescribedThreePowerLimitBase R0) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 K))) :
    ∃ psi : CoordinateRing R0 →ₐ[R0] R,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        Spec.map (CommRingCat.ofHom psi.toRingHom) = h ≫ prescribedThreePowerLimitBase R0 ∧
      Spec.map (CommRingCat.ofHom psi.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 R)) := by
  let A := prescribedLimitFieldFamily R0 h
  let P := prescribedLimitFieldFirst R0 h
  let Q := prescribedLimitFieldSecond R0 h
  letI : SmoothOfRelativeDimension 1 A.hom := prescribedLimitFieldFamily_relativeDimension R0 h
  have hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom,
      A.toCommGroupSchemeOver.IsDrinfeldBasisOver (3^n) (𝟙 _) P Q :=
    prescribedLimitFieldFamily_allThreePower_basis R0 h
  have hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q :=
    prescribedLimitField_isDrinfeldBasis R0 h
  obtain ⟨M,hM,E,U,V,hUV,hU,hV⟩ :=
    intrinsicAllThreePower_exists_markedDVRModel R A h2 h3 hfull P Q hb
  letI := hM
  let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let G := M.toCommGroupSchemeOver.baseChange η
  let e₁ := G.groupObjectIsoCarrier A.toCommGroupSchemeOver E
  have he₁ : OriginalMarkedCarrierComparison (M.baseChange η) A
      (M.localMarkedLiftSection η U) (M.localMarkedLiftSection η V) P Q e₁ := by
    refine ⟨G.groupObjectIsoCarrier_over A.toCommGroupSchemeOver E,
      G.groupObjectIsoCarrier_origin A.toCommGroupSchemeOver E,?_,?_⟩
    · have hh := congrArg Subtype.val hU
      change (M.localMarkedLiftSection η U).val ≫ e₁.hom = P.val at hh
      exact hh
    · have hh := congrArg Subtype.val hV
      change (M.localMarkedLiftSection η V).val ≫ e₁.hom = Q.val at hh
      exact hh
  let phi := prescribedLimitPointCoefficient R0 h hground
  let e₂ := prescribedLimitFieldCoefficientIso R0 h hground
  have he₂ : OriginalMarkedCarrierComparison A (universalMarkedPullbackObject R0 phi)
      P Q (universalMarkedPullbackFirst R0 phi) (universalMarkedPullbackSecond R0 phi) e₂ :=
    prescribedLimitFieldCoefficient_marked R0 h hground
  have he : OriginalMarkedCarrierComparison (M.baseChange η)
      (universalMarkedPullbackObject R0 phi)
      (M.localMarkedLiftSection η U) (M.localMarkedLiftSection η V)
      (universalMarkedPullbackFirst R0 phi) (universalMarkedPullbackSecond R0 phi)
      (e₁ ≪≫ e₂) := by
    rcases he₁ with ⟨hbase,hzero,hfirst,hsecond⟩
    rcases he₂ with ⟨hbase',hzero',hfirst',hsecond'⟩
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Iso.trans_hom,Category.assoc,hbase'] using! hbase
    · simpa only [Iso.trans_hom,← Category.assoc,hzero] using! hzero'
    · simpa only [Iso.trans_hom,← Category.assoc,hfirst] using! hfirst'
    · simpa only [Iso.trans_hom,← Category.assoc,hsecond] using! hsecond'
  obtain ⟨psi,hcomp,hpsi,hgeneric,hcomparison⟩ :=
    exists_originalMarked_integralClassifier_extension R0 M U V hUV h3 phi (e₁ ≪≫ e₂) he
  refine ⟨psi,?_,hpsi⟩
  exact hgeneric.trans (prescribedLimitPointCoefficient_spec R0 h hground)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitPoint_exists_integralCoefficient
