import RequestProject.Vasiu.AwayPeriodOriginalFinitePoint
import RequestProject.Vasiu.StandardModularResidualPeriodMarking
import RequestProject.Vasiu.OriginalMarkedIsoclassEquiv
import RequestProject.Vasiu.UniversalMarkedPullbackNativeIso
import RequestProject.Vasiu.ProjectiveVariableChangeInverseEquationSections

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# The classifier of a period curve is its explicit level-three normal form

`classifierAlgHom` is defined by descent from the universal marked abelian scheme, while
`residualPeriodClassifyingMap` is defined by an explicit change of Weierstrass coordinates. This
file proves that they agree on every period curve with an arbitrary integral marking. It is the
link between the scheme-theoretic finite stages and the adelic level-three uniformization.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open WeierstrassCubic WeierstrassCurve
open GeneralLinearTwoAwayFromPCompactness
open StandardModularIntegralLevelThree OriginalMarkedFamily

/-- A marked family carried by a Weierstrass curve `W` whose marked sections become the normal-form
points of `phi` after an admissible change of variables is classified by `phi`. -/
theorem classifierAlgHom_eq_of_variableChange
    (W : WeierstrassCurve ℂ) [W.IsElliptic] (M : OriginalMarkedFamily ℂ)
    (hfam : M.family = ellipticCubicAbelianScheme W)
    (phi : CoordinateRing ℚ →ₐ[ℚ] ℂ) (V : VariableChange ℂ) (x0 y0 x1 y1 : ℂ)
    (hP : W.toAffine.Nonsingular x0 y0) (hQ : W.toAffine.Nonsingular x1 y1)
    (h1 : HEq M.first (affinePointToSection W (.some _ _ hP)))
    (h2 : HEq M.second (affinePointToSection W (.some _ _ hQ)))
    (hV : V • W = ((universalMarkedPresentation ℚ).map phi.toRingHom).curve)
    (hx0 : StandardModularFineLevelThreeScheme.variableChangeX V x0 =
      ((universalMarkedPresentation ℚ).map phi.toRingHom).marking.xP)
    (hy0 : StandardModularFineLevelThreeScheme.variableChangeY V x0 y0 =
      ((universalMarkedPresentation ℚ).map phi.toRingHom).marking.yP)
    (hx1 : StandardModularFineLevelThreeScheme.variableChangeX V x1 =
      ((universalMarkedPresentation ℚ).map phi.toRingHom).marking.xQ)
    (hy1 : StandardModularFineLevelThreeScheme.variableChangeY V x1 y1 =
      ((universalMarkedPresentation ℚ).map phi.toRingHom).marking.yQ) :
    classifierAlgHom ℚ M = phi := by
  obtain ⟨F,_,P,Q,_,_⟩ := M
  dsimp only at hfam h1 h2
  subst hfam
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  rw [← classifierAlgHom_universalPullback ℚ phi]
  apply (classifierAlgHom_eq_iff ℚ _ _).2
  let N := (universalMarkedPresentation ℚ).map phi.toRingHom
  let e := projectiveVariableChangeIsoOfCurveEq W V N.curve hV
  let d := universalMarkedPullbackNativeIso ℚ phi
  refine ⟨e.symm ≪≫ d.symm, ?_, ?_, ?_, ?_⟩
  · change (e.inv ≫ d.inv) ≫ (universalMarkedPullbackObject ℚ phi).hom = structureMorphism W
    rw [Category.assoc, ← universalMarkedPullbackNativeIso_over ℚ phi, Iso.inv_hom_id_assoc,
      Iso.inv_comp_eq]
    exact (projectiveVariableChangeIsoOfCurveEq_over W V N.curve hV).symm
  · change yOriginSection W ≫ e.inv ≫ d.inv = (universalMarkedPullbackObject ℚ phi).one
    have h := projectiveVariableChangeIsoOfCurveEq_origin W V N.curve hV
    rw [← h, Category.assoc, Iso.hom_inv_id_assoc, Iso.comp_inv_eq]
    exact (universalMarkedPullbackNativeIso_origin ℚ phi).symm
  · change affineAlgSection W (affineEquationAlgHom W hP.1) ≫ e.inv ≫ d.inv =
      (universalMarkedPullbackFirst ℚ phi).val
    rw [← Category.assoc, Iso.comp_inv_eq]
    refine Eq.trans ?_ (universalMarkedPullbackNativeIso_first ℚ phi).symm
    exact projectiveVariableChangeInverseEquationSection W V N.curve hV x0 y0 _ _ hP.1
      N.isLevel.equation_P hx0 hy0
  · change affineAlgSection W (affineEquationAlgHom W hQ.1) ≫ e.inv ≫ d.inv =
      (universalMarkedPullbackSecond ℚ phi).val
    rw [← Category.assoc, Iso.comp_inv_eq]
    refine Eq.trans ?_ (universalMarkedPullbackNativeIso_second ℚ phi).symm
    exact projectiveVariableChangeInverseEquationSection W V N.curve hV x1 y1 _ _ hQ.1
      N.isLevel.equation_Q hx1 hy1

theorem periodLevelMatrixPoint_three (J : HodgeDomain) (g : ResidualLevelThreeBasis)
    (x : ZMod 3 × ZMod 3) :
    periodLevelMatrixPoint J 3 (by decide) g x = residualPeriodPoint J g x := by
  change periodLevelPoint J 3 (periodLevelBasisChange 3 g x).1.val
      (periodLevelBasisChange 3 g x).2.val =
    thirdPeriodPoint J (residualBasisChange g x).1.val (residualBasisChange g x).2.val
  unfold periodLevelPoint thirdPeriodPoint
  norm_num
  rfl

local instance periodFamilyElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

/-- The classifier of the actual marked period family is the explicit residual level-three map. -/
theorem classifierAlgHom_awayPeriodOriginalMarkedFamily (p : ℕ) (hp : p.Prime)
    (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    classifierAlgHom ℚ (awayPeriodOriginalMarkedFamily p hp h3p J k) =
      residualPeriodClassifyingMap J (awayIntegralMatrixResidue p hp 3 (by decide) h3p k) := by
  obtain ⟨V,x0,y0,x1,y1,hP,hQ,hp0,hq0,hV,hu0,hu1,hu2,hu3⟩ :=
    residualPeriodClassifyingMap_spec J (awayIntegralMatrixResidue p hp 3 (by decide) h3p k)
  refine classifierAlgHom_eq_of_variableChange (model J) _ rfl _ V x0 y0 x1 y1 hP hQ
    (heq_of_eq ?_) (heq_of_eq ?_) hV ?_ ?_ ?_ ?_
  · exact congrArg (affinePointToSection (model J))
      ((periodLevelMatrixPoint_three J _ (1,0)).trans hp0.symm)
  · exact congrArg (affinePointToSection (model J))
      ((periodLevelMatrixPoint_three J _ (0,1)).trans hq0.symm)
  · exact hu0.trans (map_zero _).symm
  · exact hu1.trans (map_zero _).symm
  · exact hu2
  · exact hu3

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.classifierAlgHom_awayPeriodOriginalMarkedFamily
