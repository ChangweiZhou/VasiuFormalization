import RequestProject.Vasiu.StandardModularMarkedPeriodComparison
import RequestProject.Vasiu.UniversalMarkedPullbackNativeIso
import RequestProject.Vasiu.ProjectiveVariableChangeInverseEquationSections

/-! The actual period classifier produces a pointed, ordered-marked native
scheme isomorphism to its original universal pullback. No completeness of the
period moduli map, analytic-space isomorphism, or arithmetic canonicity is
asserted. The two source sections are tied to the literal one-third periods. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass StandardModularEllipticLattice
open StandardModularLatticeDiscriminant WeierstrassCubic WeierstrassCurve
open StandardModularIntegralLevelThree

 theorem exists_markedPeriod_originalFamilyIso (J : HodgeDomain) :
    ∃ e : projectiveScheme (model J) ≅
        (universalMarkedPullbackObject ℚ (markedPeriodClassifyingMap J)).carrier,
      e.hom ≫ (universalMarkedPullbackObject ℚ (markedPeriodClassifyingMap J)).hom =
        structureMorphism (model J) ∧
      yOriginSection (model J) ≫ e.hom =
        (universalMarkedPullbackObject ℚ (markedPeriodClassifyingMap J)).one ∧
      ∃ x0 y0 x1 y1 : ℂ,
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        Affine.Point.some _ _ hP = thirdPeriodPoint J 1 0 ∧
        Affine.Point.some _ _ hQ = thirdPeriodPoint J 0 1 ∧
        affineAlgSection (model J) (affineEquationAlgHom (model J) hP.1) ≫ e.hom =
          (universalMarkedPullbackFirst ℚ (markedPeriodClassifyingMap J)).val ∧
        affineAlgSection (model J) (affineEquationAlgHom (model J) hQ.1) ≫ e.hom =
          (universalMarkedPullbackSecond ℚ (markedPeriodClassifyingMap J)).val := by
  obtain ⟨V,x0,y0,x1,y1,hP,hQ,hp,hq,hV,hx0,hy0,hx1,hy1⟩ :=
    markedPeriodClassifyingMap_spec J
  let phi := markedPeriodClassifyingMap J
  let N : MarkedPresentation ℂ := (universalMarkedPresentation ℚ).map phi.toRingHom
  have hcurve : V • model J = N.curve := hV
  letI : (model J).IsElliptic := periodPair_model_isElliptic (periodPair J)
  let c := projectiveVariableChangeIsoOfCurveEq (model J) V N.curve hcurve
  let d := universalMarkedPullbackNativeIso ℚ phi
  let e := c.symm ≪≫ d.symm
  have hc : c.hom ≫ structureMorphism (model J) = structureMorphism N.curve :=
    projectiveVariableChangeIsoOfCurveEq_over (model J) V N.curve hcurve
  have hd : d.hom ≫ structureMorphism N.curve = (universalMarkedPullbackObject ℚ phi).hom :=
    universalMarkedPullbackNativeIso_over ℚ phi
  have hc0 : yOriginSection N.curve ≫ c.hom = yOriginSection (model J) :=
    projectiveVariableChangeIsoOfCurveEq_origin (model J) V N.curve hcurve
  have hd0 : (universalMarkedPullbackObject ℚ phi).one ≫ d.hom = yOriginSection N.curve :=
    universalMarkedPullbackNativeIso_origin ℚ phi
  have hPc : affineAlgSection (model J) (affineEquationAlgHom (model J) hP.1) ≫ c.inv =
      N.firstSection := by
    exact projectiveVariableChangeInverseEquationSection (model J) V N.curve hcurve
      x0 y0 N.marking.xP N.marking.yP hP.1 N.isLevel.equation_P
      (by simpa only [N,phi,MarkedPresentation.map,universalMarkedPresentation,
        universalCoordinateMarking,VasiuFLT.ModularCurve.LevelPData.map,
        StandardModularFineLevelThreeScheme.variableChangeX,map_zero] using hx0)
      (by simpa only [N,phi,MarkedPresentation.map,universalMarkedPresentation,
        universalCoordinateMarking,VasiuFLT.ModularCurve.LevelPData.map,
        StandardModularFineLevelThreeScheme.variableChangeY,map_zero] using hy0)
  have hQc : affineAlgSection (model J) (affineEquationAlgHom (model J) hQ.1) ≫ c.inv =
      N.secondSection := by
    exact projectiveVariableChangeInverseEquationSection (model J) V N.curve hcurve
      x1 y1 N.marking.xQ N.marking.yQ hQ.1 N.isLevel.equation_Q hx1 hy1
  refine ⟨e,?_,?_,x0,y0,x1,y1,hP,hQ,hp,hq,?_,?_⟩
  · change (c.inv ≫ d.inv) ≫ (universalMarkedPullbackObject ℚ phi).hom = _
    rw [←hd,Category.assoc,Iso.inv_hom_id_assoc,←hc,Iso.inv_hom_id_assoc]
  · change yOriginSection (model J) ≫ (c.inv ≫ d.inv) = _
    rw [←hc0]
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    rw [←hd0,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · change affineAlgSection (model J) (affineEquationAlgHom (model J) hP.1) ≫
      (c.inv ≫ d.inv) = _
    rw [←Category.assoc,hPc,←universalMarkedPullbackNativeIso_first ℚ phi,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · change affineAlgSection (model J) (affineEquationAlgHom (model J) hQ.1) ≫
      (c.inv ≫ d.inv) = _
    rw [←Category.assoc,hQc,←universalMarkedPullbackNativeIso_second ℚ phi,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_markedPeriod_originalFamilyIso
