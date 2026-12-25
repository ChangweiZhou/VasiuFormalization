import RequestProject.Vasiu.PeriodFamilyClassifier
import RequestProject.Vasiu.MarkedCartesianComparisonUnique
import RequestProject.Vasiu.OriginalMarkedClassifierCartesianProjection
import RequestProject.Vasiu.StageAffineCoordinates
import RequestProject.Vasiu.AwayPeriodOriginalResidueInvariance

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Values of the coordinate functions of a stage at a period point

The projection of a period curve to the universal curve is the explicit change of Weierstrass
coordinates. So the affine coordinates of the marked sections of the stage take, at a period point,
the changed coordinates of the division points.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open WeierstrassCubic WeierstrassCurve GeneralLinearTwoAwayFromPCompactness
open StandardModularIntegralLevelThree OriginalMarkedFamily StandardModularUniversalProjectiveCurve

/-- The marked family carried by a Weierstrass curve with two affine marked points. -/
def weierstrassMarkedFamily (W : WeierstrassCurve ℂ) [W.IsElliptic] {x0 y0 x1 y1 : ℂ}
    (hP : W.toAffine.Nonsingular x0 y0) (hQ : W.toAffine.Nonsingular x1 y1)
    (b : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _)
      (affinePointToSection W (.some _ _ hP)) (affinePointToSection W (.some _ _ hQ))) :
    OriginalMarkedFamily ℂ where
  family := ellipticCubicAbelianScheme W
  relativeDimension := projectiveScheme_structure_smoothOfRelativeDimension W
  first := affinePointToSection W (.some _ _ hP)
  second := affinePointToSection W (.some _ _ hQ)
  basis := b
  three_isUnit := isUnit_iff_ne_zero.mpr (by norm_num)

/-- For a marked family on a Weierstrass curve with a normalising change of variables, the
classifying projection sends a point `(x, y)` to the changed point of the universal curve. -/
theorem affine_comp_classifierProjection
    (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (phi : CoordinateRing ℚ →ₐ[ℚ] ℂ) (V : VariableChange ℂ) (x0 y0 x1 y1 : ℂ)
    (hP : W.toAffine.Nonsingular x0 y0) (hQ : W.toAffine.Nonsingular x1 y1)
    (b : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3 (𝟙 _)
      (affinePointToSection W (.some _ _ hP)) (affinePointToSection W (.some _ _ hQ)))
    (hV : V • W = ((universalMarkedPresentation ℚ).map phi.toRingHom).curve)
    (hx0 : StandardModularFineLevelThreeScheme.variableChangeX V x0 =
      ((universalMarkedPresentation ℚ).map phi.toRingHom).marking.xP)
    (hy0 : StandardModularFineLevelThreeScheme.variableChangeY V x0 y0 =
      ((universalMarkedPresentation ℚ).map phi.toRingHom).marking.yP)
    (hx1 : StandardModularFineLevelThreeScheme.variableChangeX V x1 =
      ((universalMarkedPresentation ℚ).map phi.toRingHom).marking.xQ)
    (hy1 : StandardModularFineLevelThreeScheme.variableChangeY V x1 y1 =
      ((universalMarkedPresentation ℚ).map phi.toRingHom).marking.yQ)
    (x y : ℂ) (hU : W.toAffine.Nonsingular x y)
    (γ : AffineCoordinateRing (universalCurve ℚ) →+* ℂ)
    (hγ : Spec.map (CommRingCat.ofHom γ) ≫
      WeierstrassCubic.affineChartInclusion (universalCurve ℚ) =
        (classifierProjectedSection ℚ (weierstrassMarkedFamily W hP hQ b)
          (affinePointToSection W (.some _ _ hU))).val) :
    γ (affineX _) = StandardModularFineLevelThreeScheme.variableChangeX V x ∧
      γ (affineY _) = StandardModularFineLevelThreeScheme.variableChangeY V x y := by
  let M := weierstrassMarkedFamily W hP hQ b
  have hcl : classifierAlgHom ℚ M = phi :=
    classifierAlgHom_eq_of_variableChange W M rfl phi V x0 y0 x1 y1 hP hQ HEq.rfl HEq.rfl hV
      hx0 hy0 hx1 hy1
  let N := (universalMarkedPresentation ℚ).map phi.toRingHom
  let e := projectiveVariableChangeIsoOfCurveEq W V N.curve hV
  let c := projectiveCoefficientMap (universalCurve ℚ) phi.toRingHom
  let g : projectiveScheme W ⟶ projectiveScheme (universalCurve ℚ) := e.inv ≫ c
  have hover : e.inv ≫ structureMorphism N.curve = structureMorphism W := by
    rw [Iso.inv_comp_eq]
    exact (projectiveVariableChangeIsoOfCurveEq_over W V N.curve hV).symm
  have hg : IsPullback g (structureMorphism W) (structureMorphism (universalCurve ℚ))
      (Spec.map (CommRingCat.ofHom phi.toRingHom)) :=
    (projectiveCoefficient_isPullback (universalCurve ℚ) phi.toRingHom).of_iso
      e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [g, c])
      (by
        rw [Iso.refl_hom, Category.comp_id]
        exact (projectiveVariableChangeIsoOfCurveEq_over W V N.curve hV).symm)
      (by simp) (by simp)
  have hf := classifierProjection_cartesian ℚ M
  have hf0 := classifierProjection_origin ℚ M
  have hf1 := classifierProjection_first ℚ M
  have hf2 := classifierProjection_second ℚ M
  rw [hcl] at hf hf0 hf1 hf2
  have hinv (x y x' y' : ℂ) (hp : W.toAffine.Equation x y) (hp' : N.curve.toAffine.Equation x' y')
      (hx : StandardModularFineLevelThreeScheme.variableChangeX V x = x')
      (hy : StandardModularFineLevelThreeScheme.variableChangeY V x y = y') :
      affineAlgSection W (affineEquationAlgHom W hp) ≫ e.inv =
        affineAlgSection N.curve (affineEquationAlgHom N.curve hp') :=
    projectiveVariableChangeInverseEquationSection W V N.curve hV x y x' y' hp hp' hx hy
  have hproj : classifierProjection ℚ M = g := by
    refine markedCartesianComparison_unique (universalMarkedPresentation ℚ) phi.toRingHom
      (structureMorphism W) (classifierProjection ℚ M) hf g hg
      (yOriginSection W) (affineAlgSection W (affineEquationAlgHom W hP.1))
      (affineAlgSection W (affineEquationAlgHom W hQ.1))
      (yOriginSection_over W) (affineAlgSection_over W _) (affineAlgSection_over W _)
      hf0 ?_ hf1 ?_ hf2 ?_
    · have h := projectiveVariableChangeIsoOfCurveEq_origin W V N.curve hV
      change yOriginSection W ≫ e.inv ≫ c = _
      rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
      exact yOriginSection_projectiveCoefficientMap _ _
    · change _ ≫ e.inv ≫ c = _
      rw [← Category.assoc, hinv _ _ _ _ hP.1 N.isLevel.equation_P hx0 hy0]
      exact (universalMarkedPresentation ℚ).firstSection_coefficient phi.toRingHom
    · change _ ≫ e.inv ≫ c = _
      rw [← Category.assoc, hinv _ _ _ _ hQ.1 N.isLevel.equation_Q hx1 hy1]
      exact (universalMarkedPresentation ℚ).secondSection_coefficient phi.toRingHom
  have hval : (classifierProjectedSection ℚ M
      (affinePointToSection W (.some _ _ hU))).val =
      affineAlgSection W (affineEquationAlgHom W hU.1) ≫ e.inv ≫ c := by
    rw [classifierProjectedSection_val]
    change _ ≫ classifierProjection ℚ M = _
    rw [hproj]
    rfl
  have hp' : N.curve.toAffine.Equation (StandardModularFineLevelThreeScheme.variableChangeX V x)
      (StandardModularFineLevelThreeScheme.variableChangeY V x y) := by
    have := StandardModularFineLevelThreeScheme.variableChange_equation (V := V) hU.1
    rwa [hV] at this
  rw [hval, ← Category.assoc, hinv x y _ _ hU.1 hp' rfl rfl] at hγ
  have hc : affineAlgSection N.curve (affineEquationAlgHom N.curve hp') ≫ c =
      Spec.map (CommRingCat.ofHom ((affineEquationAlgHom N.curve hp').toRingHom.comp
        (affineCoefficientMap (universalCurve ℚ) phi.toRingHom))) ≫
        WeierstrassCubic.affineChartInclusion (universalCurve ℚ) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      ← affineChartInclusion_projectiveCoefficientMap, ← Category.assoc]
    rfl
  rw [hc] at hγ
  have hh := Spec.map_injective ((cancel_mono _).1 hγ)
  have hr : γ = (affineEquationAlgHom N.curve hp').toRingHom.comp
      (affineCoefficientMap (universalCurve ℚ) phi.toRingHom) := congrArg CommRingCat.Hom.hom hh
  constructor
  · rw [hr]
    change affineEquationAlgHom N.curve hp' (affineCoefficientMap _ _ (affineX _)) = _
    rw [affineCoefficientMap_X]
    exact affineEquationAlgHom_X _ _
  · rw [hr]
    change affineEquationAlgHom N.curve hp' (affineCoefficientMap _ _ (affineY _)) = _
    rw [affineCoefficientMap_Y]
    exact affineEquationAlgHom_Y _ _

local instance periodStageElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

/-- The value of a function on a finite stage at the point of a marked period curve. -/
def stageValue (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (i : AwayRationalDrinfeldIndex p)
    (J : HodgeDomain) (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    (awayIndependentRationalStage p i).carrier →+* ℂ :=
  (Spec.preimage (awayPeriodOriginalStagePoint p hp h3p J k i)).hom

/-- **Values at a period point.** There is one change of variables `V`, normalising the marked
period curve, such that the level-three parameters and the affine coordinates of both sections of
the stage take the changed coordinates of the corresponding division points. -/
theorem stageValue_coordinates (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)
    (i : AwayRationalDrinfeldIndex p) (J : HodgeDomain)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    let phi := residualPeriodClassifyingMap J (awayIntegralMatrixResidue p hp 3 (by decide) h3p k)
    ∃ (V : VariableChange ℂ) (x0 y0 x1 y1 : ℂ)
      (hP : (model J).toAffine.Nonsingular x0 y0) (hQ : (model J).toAffine.Nonsingular x1 y1),
      Affine.Point.some _ _ hP = awayPeriodLevelPoint p hp J 3 (by decide) h3p k (1,0) ∧
      Affine.Point.some _ _ hQ = awayPeriodLevelPoint p hp J 3 (by decide) h3p k (0,1) ∧
      V • model J = StandardModularFineLevelThreeScheme.fibreCurve
        (phi : StandardModularFineLevelThreeScheme.CoordinateRing →+* ℂ) ∧
      StandardModularFineLevelThreeScheme.variableChangeX V x0 = 0 ∧
      StandardModularFineLevelThreeScheme.variableChangeY V x0 y0 = 0 ∧
      StandardModularFineLevelThreeScheme.variableChangeX V x1 =
        phi StandardModularFineLevelThreeScheme.c ∧
      StandardModularFineLevelThreeScheme.variableChangeY V x1 y1 =
        phi (StandardModularFineLevelThreeScheme.b + StandardModularFineLevelThreeScheme.c) ∧
      (∀ a : StandardModularFineLevelThreeScheme.CoordinateRing,
        stageValue p hp h3p i J k (algebraMap (CoordinateRing ℚ) _ a) = phi a) ∧
      (∀ (x y : ℂ) (h : (model J).toAffine.Nonsingular x y), Affine.Point.some _ _ h =
          awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) i.coprime k (1,0) →
        stageValue p hp h3p i J k ((awayIndependentRationalStage p i).firstAffine (affineX _)) =
          StandardModularFineLevelThreeScheme.variableChangeX V x ∧
        stageValue p hp h3p i J k ((awayIndependentRationalStage p i).firstAffine (affineY _)) =
          StandardModularFineLevelThreeScheme.variableChangeY V x y) ∧
      (∀ (x y : ℂ) (h : (model J).toAffine.Nonsingular x y), Affine.Point.some _ _ h =
          awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) i.coprime k (0,1) →
        stageValue p hp h3p i J k ((awayIndependentRationalStage p i).secondAffine (affineX _)) =
          StandardModularFineLevelThreeScheme.variableChangeX V x ∧
        stageValue p hp h3p i J k ((awayIndependentRationalStage p i).secondAffine (affineY _)) =
          StandardModularFineLevelThreeScheme.variableChangeY V x y) := by
  intro phi
  let g := awayIntegralMatrixResidue p hp 3 (by decide) h3p k
  let D := awayIndependentRationalStage p i
  obtain ⟨V,x0,y0,x1,y1,hP,hQ,hp0,hq0,hV,hu0,hu1,hu2,hu3⟩ := residualPeriodClassifyingMap_spec J g
  have hp' : Affine.Point.some _ _ hP = awayPeriodLevelPoint p hp J 3 (by decide) h3p k (1,0) :=
    hp0.trans (periodLevelMatrixPoint_three J g (1,0)).symm
  have hq' : Affine.Point.some _ _ hQ = awayPeriodLevelPoint p hp J 3 (by decide) h3p k (0,1) :=
    hq0.trans (periodLevelMatrixPoint_three J g (0,1)).symm
  have hs := awayPeriodOriginalStagePoint_spec p hp h3p J k i
  dsimp only at hs
  have hspec : Spec.map (CommRingCat.ofHom (stageValue p hp h3p i J k)) =
      awayPeriodOriginalStagePoint p hp h3p J k i := Spec.map_preimage _
  have hb := periodLevelMatrix_isDrinfeldBasis J 3 (by decide) g
  have hM : ∃ b, awayPeriodOriginalMarkedFamily p hp h3p J k =
      weierstrassMarkedFamily (model J) hP hQ b := by
    have h1 : affinePointToSection (model J) (periodLevelMatrixPoint J 3 (by decide) g (1,0)) =
      affinePointToSection (model J) (.some _ _ hP) := congrArg _ hp'.symm
    have h2 : affinePointToSection (model J) (periodLevelMatrixPoint J 3 (by decide) g (0,1)) =
      affinePointToSection (model J) (.some _ _ hQ) := congrArg _ hq'.symm
    refine ⟨h1 ▸ h2 ▸ hb, ?_⟩
    unfold awayPeriodOriginalMarkedFamily weierstrassMarkedFamily
    congr 1
  obtain ⟨b, hM⟩ := hM
  refine ⟨V, x0, y0, x1, y1, hP, hQ, hp', hq', hV, hu0, hu1, hu2,
    hu3, ?_, ?_, ?_⟩
  · intro a
    have h1 := hs.1
    rw [← hspec, D.baseMap_eq_spec, ← Spec.map_comp,
      classifierAlgHom_awayPeriodOriginalMarkedFamily] at h1
    exact congrArg (fun f => f.hom a) (Spec.map_injective h1)
  · intro x y h hxy
    apply affine_comp_classifierProjection (model J) (residualPeriodClassifyingMap J g) V
      x0 y0 x1 y1 hP hQ b hV (hu0.trans (map_zero _).symm) (hu1.trans (map_zero _).symm) hu2 hu3 x y h
      ((stageValue p hp h3p i J k).comp D.firstAffine)
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, D.firstAffine_spec, hspec, hs.2.1]
    exact awayPeriodOriginal_projectedSection_eq _ _ hM _ _ (heq_of_eq (congrArg _ hxy.symm))
  · intro x y h hxy
    apply affine_comp_classifierProjection (model J) (residualPeriodClassifyingMap J g) V
      x0 y0 x1 y1 hP hQ b hV (hu0.trans (map_zero _).symm) (hu1.trans (map_zero _).symm) hu2 hu3 x y h
      ((stageValue p hp h3p i J k).comp D.secondAffine)
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, D.secondAffine_spec, hspec, hs.2.2]
    exact awayPeriodOriginal_projectedSection_eq _ _ hM _ _ (heq_of_eq (congrArg _ hxy.symm))

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.affine_comp_classifierProjection
#print axioms VasiuICM.StandardModularPeriodUniformization.stageValue_coordinates
