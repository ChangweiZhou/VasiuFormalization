import RequestProject.Vasiu.WeierstrassCubicInputInfinityAlgebra

/-! # The actual addition chart around zero × affine

This uses the existing Y-chart ring and affine Weierstrass coordinate ring,
with no replacement equations or geometric hypotheses supplied as data.
The domain is exactly D(E) inside their tensor product over the original A.
Its inclusion in the projective cubic's relative square and the addition
map are over the original base. The two opens D(v), D(E) cover Y×Z.

Compatibility with the existing affine-pair addition remains to be proved.
This file does not define addition around (zero, zero) in Y×Y.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


/-- Every point of the actual Y-coordinate ring satisfies its full cubic
equation. No simplification of a₂, a₄ or a₆ is used. -/
theorem yCoordinateRing_equation_map {K : Type*} [CommRing K]
    (f : YAffineRing W →+* K) :
    (W.map (f.comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)))).toProjective.Equation
      ![f (affineU W), 1, f (affineV W)] := by
  have he : Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (f.comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)))
        (f (affineU W))) (f (affineV W)) =
      f.comp (yQuotientMap W) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] <;> rfl
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, affineU]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, affineV]
  have hq : yQuotientMap W (yPolynomial W) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h : (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (f.comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)))
        (f (affineU W))) (f (affineV W))) (yPolynomial W) = 0 := by
    rw [he]
    change f (yQuotientMap W (yPolynomial W)) = 0
    rw [hq, map_zero]
  rw [WeierstrassCurve.Projective.equation_iff]
  simpa [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow,
    yPolynomial, yDehomogenize, WeierstrassCurve.Projective.polynomial,
    WeierstrassCurve.map, WeierstrassCurve.Projective.fin3_def_ext] using h

/-- The actual relative Y×Z input ring. -/
abbrev InputInfinityPairRing :=
  letI : Module A (YAffineRing W) :=
    @Algebra.toModule A (YAffineRing W)
      (inferInstance : CommSemiring A) (inferInstance : Semiring (YAffineRing W))
      (inferInstance : Algebra A (YAffineRing W))
  YAffineRing W ⊗[A] AffineCoordinateRing W

private instance inputInfinityPairRing_commRing : CommRing (InputInfinityPairRing W) :=
  Algebra.TensorProduct.instCommRing
    (R := A) (A := YAffineRing W) (B := AffineCoordinateRing W)

private instance inputInfinityPairRing_algebra : Algebra A (InputInfinityPairRing W) :=
  Algebra.TensorProduct.instAlgebra
    (R := A) (A := YAffineRing W) (B := AffineCoordinateRing W)

def inputInfinityPairLeft : YAffineRing W →+* InputInfinityPairRing W :=
  Algebra.TensorProduct.includeLeftRingHom
    (R := A) (A := YAffineRing W) (B := AffineCoordinateRing W)

def inputInfinityPairRight : AffineCoordinateRing W →+* InputInfinityPairRing W :=
  (Algebra.TensorProduct.includeRight
    (R := A) (A := YAffineRing W) (B := AffineCoordinateRing W)).toRingHom

@[simp] theorem inputInfinityPairLeft_base (a : A) :
    inputInfinityPairLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      algebraMap A (InputInfinityPairRing W) a := rfl

@[simp] theorem inputInfinityPairRight_base (a : A) :
    inputInfinityPairRight W (algebraMap A (AffineCoordinateRing W) a) =
      algebraMap A (InputInfinityPairRing W) a := by
  exact AlgHom.commutes
    (Algebra.TensorProduct.includeRight
      (R := A) (A := YAffineRing W) (B := AffineCoordinateRing W)) a

theorem inputInfinityPairLeft_equation :
    (W.map (algebraMap A (InputInfinityPairRing W))).toProjective.Equation
      ![inputInfinityPairLeft W (affineU W), 1,
        inputInfinityPairLeft W (affineV W)] := by
  have h := yCoordinateRing_equation_map W (inputInfinityPairLeft W)
  have hb : (inputInfinityPairLeft W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) =
      algebraMap A (InputInfinityPairRing W) :=
    RingHom.ext (inputInfinityPairLeft_base W)
  rwa [hb] at h

theorem inputInfinityPairRight_equation :
    (W.map (algebraMap A (InputInfinityPairRing W))).toAffine.Equation
      (inputInfinityPairRight W (affineX W)) (inputInfinityPairRight W (affineY W)) := by
  have h := affineCoordinateRing_equation_map W (inputInfinityPairRight W)
  have hb : (inputInfinityPairRight W).comp (algebraMap A (AffineCoordinateRing W)) =
      algebraMap A (InputInfinityPairRing W) :=
    RingHom.ext (inputInfinityPairRight_base W)
  rwa [hb] at h

def inputInfinityDenominator : InputInfinityPairRing W :=
  InputInfinityAlgebra.denominator (W.map (algebraMap A (InputInfinityPairRing W)))
    (inputInfinityPairLeft W (affineU W)) (inputInfinityPairLeft W (affineV W))
    (inputInfinityPairRight W (affineX W)) (inputInfinityPairRight W (affineY W))

def inputInfinityCoordinates : Fin 3 → InputInfinityPairRing W :=
  InputInfinityAlgebra.coordinates (W.map (algebraMap A (InputInfinityPairRing W)))
    (inputInfinityPairLeft W (affineU W)) (inputInfinityPairLeft W (affineV W))
    (inputInfinityPairRight W (affineX W)) (inputInfinityPairRight W (affineY W))

@[simp] theorem inputInfinityCoordinates_Z :
    inputInfinityCoordinates W 2 = inputInfinityDenominator W := rfl

/-- Public algebraic bridge for the overlap with the old affine-input locus. -/
theorem inputInfinityDenominator_identity :
    inputInfinityPairLeft W (affineV W) * inputInfinityDenominator W =
      (inputInfinityPairLeft W (affineU W) -
        inputInfinityPairRight W (affineX W) *
          inputInfinityPairLeft W (affineV W)) ^ 3 :=
  InputInfinityAlgebra.denominator_identity _ _ _ _ _
    (inputInfinityPairLeft_equation W) (inputInfinityPairRight_equation W)

/-- If v and E are units, the chord's horizontal coordinate is a unit.
Thus the new chart's affine-input overlap factors through the old secant chart. -/
theorem inputInfinityDifference_isUnit {K : Type*} [CommRing K]
    (f : InputInfinityPairRing W →+* K)
    (hv : IsUnit (f (inputInfinityPairLeft W (affineV W))))
    (he : IsUnit (f (inputInfinityDenominator W))) :
    IsUnit (f (inputInfinityPairLeft W (affineU W)) -
      f (inputInfinityPairRight W (affineX W)) *
        f (inputInfinityPairLeft W (affineV W))) := by
  apply (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
  have h := congrArg f (inputInfinityDenominator_identity W)
  simp only [map_mul, map_pow, map_sub] at h
  rw [← h]
  exact hv.mul he

theorem inputInfinityCoordinates_equation :
    (W.map (algebraMap A (InputInfinityPairRing W))).toProjective.Equation
      (inputInfinityCoordinates W) :=
  InputInfinityAlgebra.coordinates_equation _ _ _ _ _
    (inputInfinityPairLeft_equation W) (inputInfinityPairRight_equation W)

/-- The denominator is identically one on every specialization with first
input [0:1:0], over an arbitrary target ring, including a nonreduced one. -/
theorem inputInfinityDenominator_map_eq_one {K : Type*} [CommRing K]
    (f : InputInfinityPairRing W →+* K)
    (hu : f (inputInfinityPairLeft W (affineU W)) = 0)
    (hv : f (inputInfinityPairLeft W (affineV W)) = 0) :
    f (inputInfinityDenominator W) = 1 := by
  exact InputInfinityAlgebra.denominator_map_zero _ _ _ _ _ f hu hv

/-- The homogeneous formula restricts to the second input on zero×affine. -/
theorem inputInfinityCoordinates_map_zero {K : Type*} [CommRing K]
    (f : InputInfinityPairRing W →+* K)
    (hu : f (inputInfinityPairLeft W (affineU W)) = 0)
    (hv : f (inputInfinityPairLeft W (affineV W)) = 0) :
    (fun i => f (inputInfinityCoordinates W i)) =
      ![f (inputInfinityPairRight W (affineX W)),
        f (inputInfinityPairRight W (affineY W)), 1] := by
  exact InputInfinityAlgebra.coordinates_map_zero _ _ _ _ _ f hu hv

abbrev InputInfinityRing := Localization.Away (inputInfinityDenominator W)

def inputInfinityBaseMap : A →+* InputInfinityRing W :=
  (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)).comp
    (algebraMap A (InputInfinityPairRing W))

def inputInfinityInverse : InputInfinityRing W :=
  IsLocalization.Away.invSelf (S := InputInfinityRing W) (inputInfinityDenominator W)

def inputInfinitySumX : InputInfinityRing W :=
  algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
    (inputInfinityCoordinates W 0) * inputInfinityInverse W

def inputInfinitySumY : InputInfinityRing W :=
  algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
    (inputInfinityCoordinates W 1) * inputInfinityInverse W

theorem inputInfinitySum_equation :
    (W.map (inputInfinityBaseMap W)).toAffine.Equation
      (inputInfinitySumX W) (inputInfinitySumY W) := by
  have hmap := WeierstrassCurve.Projective.Equation.map
    (W' := (W.map (algebraMap A (InputInfinityPairRing W))).toProjective)
    (P := inputInfinityCoordinates W)
    (algebraMap (InputInfinityPairRing W) (InputInfinityRing W))
    (inputInfinityCoordinates_equation W)
  have hm : (W.map (inputInfinityBaseMap W)).toProjective.Equation
      (fun i => algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
        (inputInfinityCoordinates W i)) := by
    simpa only [WeierstrassCurve.toProjective, WeierstrassCurve.map_map,
      inputInfinityBaseMap, Function.comp_def] using! hmap
  have hs : (W.map (inputInfinityBaseMap W)).toProjective.Equation
      (fun i => algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
        (inputInfinityCoordinates W i) * inputInfinityInverse W) := by
    rw [WeierstrassCurve.Projective.equation_iff] at hm ⊢
    linear_combination inputInfinityInverse W ^ 3 * hm
  have hcoords :
      (fun i => algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
        (inputInfinityCoordinates W i) * inputInfinityInverse W) =
      ![inputInfinitySumX W, inputInfinitySumY W, 1] := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact IsLocalization.Away.mul_invSelf
        (S := InputInfinityRing W) (inputInfinityDenominator W)
  rw [hcoords] at hs
  exact (WeierstrassCurve.Projective.equation_some _ _).mp hs

private theorem inputInfinitySum_relation :
    W.toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (inputInfinityBaseMap W) (inputInfinitySumX W))
      (inputInfinitySumY W) = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply, ← WeierstrassCurve.Affine.map_polynomial]
  exact inputInfinitySum_equation W

/-- The actual output map on coordinate rings, descended through the original
affine Weierstrass equation. -/
def inputInfinitySumRingHom : AffineCoordinateRing W →+* InputInfinityRing W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (inputInfinityBaseMap W) (inputInfinitySumX W))
    (inputInfinitySumY W) (inputInfinitySum_relation W)

@[simp] theorem inputInfinitySumRingHom_X :
    inputInfinitySumRingHom W (affineX W) = inputInfinitySumX W := by
  change AdjoinRoot.lift _ _ (inputInfinitySum_relation W)
    (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = inputInfinitySumX W
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem inputInfinitySumRingHom_Y :
    inputInfinitySumRingHom W (affineY W) = inputInfinitySumY W := by
  change AdjoinRoot.lift _ _ (inputInfinitySum_relation W)
    (AdjoinRoot.root W.toAffine.polynomial) = inputInfinitySumY W
  exact AdjoinRoot.lift_root _

@[simp] theorem inputInfinitySumRingHom_base (a : A) :
    inputInfinitySumRingHom W (algebraMap A (AffineCoordinateRing W) a) =
      inputInfinityBaseMap W a := by
  change AdjoinRoot.lift _ _ (inputInfinitySum_relation W)
    (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = inputInfinityBaseMap W a
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

/-- The existing actual Y-chart, now exposed as an input inclusion. -/
def inputYChartInclusion :
    Spec (CommRingCat.of (YAffineRing W)) ⟶ projectiveScheme W :=
  (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι

instance inputYChartInclusion_isOpenImmersion :
    IsOpenImmersion (inputYChartInclusion W) := by
  dsimp only [inputYChartInclusion]
  infer_instance

@[reassoc] theorem inputYChartInclusion_over :
    inputYChartInclusion W ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))) :=
  yChartIso_over W

private def inputInfinityPairInclusion :
    pullback (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (inputYChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance inputInfinityPairInclusion_isOpenImmersion :
    IsOpenImmersion (inputInfinityPairInclusion W) := by
  dsimp only [inputInfinityPairInclusion]
  infer_instance

/-- The actual Y×Z input spectrum in the original relative square. -/
def inputInfinityPairOpenInclusion : Spec (CommRingCat.of (InputInfinityPairRing W)) ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  (pullbackSpecIso A (YAffineRing W) (AffineCoordinateRing W)).inv ≫
    inputInfinityPairInclusion W

instance inputInfinityPairOpenInclusion_isOpenImmersion :
    IsOpenImmersion (inputInfinityPairOpenInclusion W) := by
  dsimp only [inputInfinityPairOpenInclusion]
  infer_instance

def inputInfinityScheme : Scheme := Spec (CommRingCat.of (InputInfinityRing W))

/-- Precisely D(E) in the actual Y×Z ring, embedded in the projective square. -/
def inputInfinityOpenInclusion : inputInfinityScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (InputInfinityPairRing W) (InputInfinityRing W))) ≫
      inputInfinityPairOpenInclusion W

instance inputInfinityOpenInclusion_isOpenImmersion :
    IsOpenImmersion (inputInfinityOpenInclusion W) := by
  dsimp only [inputInfinityOpenInclusion]
  infer_instance

@[reassoc] theorem inputInfinityOpenInclusion_fst :
    inputInfinityOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (InputInfinityPairRing W) (InputInfinityRing W)).comp
          (inputInfinityPairLeft W))) ≫ inputYChartInclusion W := by
  simp only [inputInfinityOpenInclusion, inputInfinityPairOpenInclusion,
    inputInfinityPairInclusion, pullback.map, Category.assoc,
    pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem inputInfinityOpenInclusion_snd :
    inputInfinityOpenInclusion W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (InputInfinityPairRing W) (InputInfinityRing W)).comp
          (inputInfinityPairRight W))) ≫ affineChartInclusion W := by
  simp only [inputInfinityOpenInclusion, inputInfinityPairOpenInclusion,
    inputInfinityPairInclusion, pullback.map, Category.assoc,
    pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem inputInfinityOpenInclusion_over :
    inputInfinityOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W = Spec.map (CommRingCat.ofHom (inputInfinityBaseMap W)) := by
  rw [← Category.assoc, inputInfinityOpenInclusion_fst, Category.assoc,
    inputYChartInclusion_over, ← Spec.map_comp]
  rfl

/-- The addition chart has affine output, even along the infinite first input. -/
def inputInfinitySum : inputInfinityScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (inputInfinitySumRingHom W)) ≫ affineChartInclusion W

@[reassoc] theorem inputInfinitySum_over :
    inputInfinitySum W ≫ structureMorphism W =
      inputInfinityOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W := by
  rw [inputInfinityOpenInclusion_over]
  simp only [inputInfinitySum, Category.assoc, affineChartInclusion_over]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact inputInfinitySumRingHom_base W

/-- Coverage within the actual Y×Z ring. No ellipticity hypothesis is needed. -/
theorem inputInfinityCoverGenerators_span_eq_top :
    Ideal.span ({inputInfinityPairLeft W (affineV W),
      inputInfinityDenominator W} : Set (InputInfinityPairRing W)) = ⊤ :=
  InputInfinityAlgebra.generators_span_eq_top _ _ _ _ _
    (inputInfinityPairLeft_equation W)

def inputInfinityCoverGenerators : Fin 2 → InputInfinityPairRing W :=
  ![inputInfinityPairLeft W (affineV W), inputInfinityDenominator W]

theorem inputInfinityCoverGenerators_span_range :
    Ideal.span (Set.range (inputInfinityCoverGenerators W)) = ⊤ := by
  simpa only [inputInfinityCoverGenerators, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, Set.singleton_union] using inputInfinityCoverGenerators_span_eq_top W

/-- One chart is the first input's Z≠0 locus, the other is exactly D(E). -/
def inputInfinityAffinePairCover :
    (Spec (CommRingCat.of (InputInfinityPairRing W))).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (InputInfinityPairRing W))
    (inputInfinityCoverGenerators W) (inputInfinityCoverGenerators_span_range W)

end VasiuICM.WeierstrassCubic
