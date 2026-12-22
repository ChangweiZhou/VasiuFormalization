import RequestProject.Vasiu.AwayPeriodOriginalLimitPoint
import RequestProject.Vasiu.AwayPeriodMarkedFamilyMultiplication
import RequestProject.Vasiu.OriginalRationalClassifierMatrixPoint
import RequestProject.Vasiu.AwayIndependentRationalIntegralLimitAction

/-! Genuine original finite/limit period points respect the actual original
inverse-residue integral action at EVERY arbitrary integral marking k.
The inverse on the analytic right parameter is explicit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
open GeneralLinearTwoAwayFromPCompactness StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily AbelianSchemeCore
local instance periodOriginalIntegralEquivarianceElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
variable (k u : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))

 theorem awayPeriodOriginalStagePoint_matrix (i : AwayRationalDrinfeldIndex p) :
    awayPeriodOriginalStagePoint p hp h3p J k i ≫
      originalStageMatrixMap ℚ (awayIndependentRationalStage p i) i.three_dvd
        (awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime u) =
    awayPeriodOriginalStagePoint p hp h3p J (k*u) i := by
  let D := awayIndependentRationalStage p i
  let M := awayPeriodOriginalMarkedFamily p hp h3p J k
  let L := awayPeriodOriginalMarkedFamily p hp h3p J (k*u)
  have hi : 0 < i.val := by have := i.two_le; omega
  letI : NeZero i.val := ⟨Nat.ne_of_gt hi⟩
  let A := awayIntegralMatrixResidue p hp i.val (Nat.ne_of_gt hi) i.coprime k
  let B := awayIntegralMatrixResidue p hp i.val (Nat.ne_of_gt hi) i.coprime u
  let C := awayIntegralMatrixResidue p hp 3 (by decide) h3p u
  let U := affinePointToSection (model J) (periodLevelMatrixPoint J i.val hi A (1,0))
  let V := affinePointToSection (model J) (periodLevelMatrixPoint J i.val hi A (0,1))
  let U' := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime (k*u) (1,0))
  let V' := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime (k*u) (0,1))
  have hs := awayPeriodOriginalStagePoint_spec p hp h3p J k i
  have ht := awayPeriodOriginalStagePoint_spec p hp h3p J (k*u) i
  have hred : Matrix.GeneralLinearGroup.map (ZMod.castHom i.three_dvd (ZMod 3)) B = C :=
    awayIntegralMatrixResidue_reduce p hp 3 i.val (by decide) (Nat.ne_of_gt hi)
      h3p i.coprime i.three_dvd u
  have hx := originalRationalClassifierPoint_matrix_spec D M
    (awayPeriodOriginalStagePoint p hp h3p J k i) U V hs.1 hs.2.1 hs.2.2 i.three_dvd B
  change
    (awayPeriodOriginalStagePoint p hp h3p J k i ≫ originalStageMatrixMap ℚ D i.three_dvd B) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ
        (M.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom i.three_dvd (ZMod 3)) B))).toRingHom) ∧
    (awayPeriodOriginalStagePoint p hp h3p J k i ≫ originalStageMatrixMap ℚ D i.three_dvd B) ≫ D.first.val =
      (classifierProjectedSection ℚ
        (M.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom i.three_dvd (ZMod 3)) B))
        (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) U V B.val)).val ∧
    (awayPeriodOriginalStagePoint p hp h3p J k i ≫ originalStageMatrixMap ℚ D i.three_dvd B) ≫ D.second.val =
      (classifierProjectedSection ℚ
        (M.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom i.three_dvd (ZMod 3)) B))
        (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) U V B.val)).val at hx
  rw [hred] at hx
  have he : OriginalMarkedCarrierComparison (M.matrix C).family L.family
      (M.matrix C).first (M.matrix C).second L.first L.second (Iso.refl _) :=
    awayPeriodOriginalMarkedFamily_mul_marked p hp h3p J k u
  have hc : classifierAlgHom ℚ (M.matrix C)=classifierAlgHom ℚ L :=
    awayPeriodOriginalMarkedFamily_mul_classifier p hp h3p J k u
  have hU : M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) U V B.val = U' := by
    change (projectiveCommGroupScheme (model J)).matrixFirstSection (𝟙 _) U V B.val = _
    dsimp only [U',awayPeriodLevelPoint]
    rw [map_mul]
    exact periodLevelMatrixSection_first_mul J i.val hi A B
  have hV : M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) U V B.val = V' := by
    change (projectiveCommGroupScheme (model J)).matrixSecondSection (𝟙 _) U V B.val = _
    dsimp only [V',awayPeriodLevelPoint]
    rw [map_mul]
    exact periodLevelMatrixSection_second_mul J i.val hi A B
  have hP := classifierProjectedSection_markedIso ℚ (M.matrix C) L (Iso.refl _) he
    (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) U V B.val) U'
    (by simpa only [Iso.refl_hom,Category.comp_id] using! congrArg Subtype.val hU)
  have hQ := classifierProjectedSection_markedIso ℚ (M.matrix C) L (Iso.refl _) he
    (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) U V B.val) V'
    (by simpa only [Iso.refl_hom,Category.comp_id] using! congrArg Subtype.val hV)
  letI : Algebra (CoordinateRing ℚ) ℂ := (classifierAlgHom ℚ L).toRingHom.toAlgebra
  apply D.points_ext
  · exact hx.1.trans (congrArg (fun a => Spec.map (CommRingCat.ofHom a.toRingHom)) hc)
  · exact ht.1
  · exact hx.2.1.trans (hP.trans ht.2.1.symm)
  · exact hx.2.2.trans (hQ.trans ht.2.2.symm)

 theorem awayPeriodOriginalStagePoint_integral
    (g : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) (i : AwayRationalDrinfeldIndex p) :
    awayPeriodOriginalStagePoint p hp h3p J k i ≫ awayIndependentRationalIntegralStageMap p hp g i =
      awayPeriodOriginalStagePoint p hp h3p J (k * awayIntegralLevelMatrixHom p hp g⁻¹) i :=
  awayPeriodOriginalStagePoint_matrix p hp h3p J k (awayIntegralLevelMatrixHom p hp g⁻¹) i

 theorem awayPeriodOriginalLimitPoint_integral
    (g : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    awayPeriodOriginalLimitPoint p hp h3p J k ≫ awayIndependentRationalIntegralLimitMap p hp g =
      awayPeriodOriginalLimitPoint p hp h3p J (k * awayIntegralLevelMatrixHom p hp g⁻¹) := by
  apply awayIndependentRationalLimit_hom_ext p
  intro i
  rw [Category.assoc,awayIndependentRationalIntegralLimitMap_projection,
    ← Category.assoc,awayPeriodOriginalLimitPoint_projection,awayPeriodOriginalLimitPoint_projection]
  exact awayPeriodOriginalStagePoint_integral p hp h3p J k g i

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalStagePoint_matrix
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalLimitPoint_integral
