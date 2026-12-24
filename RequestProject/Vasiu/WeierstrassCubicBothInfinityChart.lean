import RequestProject.Vasiu.WeierstrassCubicBothInfinityAlgebra
import RequestProject.Vasiu.WeierstrassCubicInputInfinityChart

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! # An actual addition neighborhood of (O,O)

The input ring is the actual Y-chart tensor square. Three successive principal
opens invert the divided-difference denominator, the line's leading denominator,
and the output Y coordinate. The output is descended through the original
Y-chart equation. The resulting open immersion and output morphism are over
the original coefficient ring. The actual origin pair factors through the open,
and the output there is the actual origin section.

No global coverage, agreement with other addition charts, or group law is
asserted here. No ellipticity or reducedness assumption is used.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


private theorem bothInfinityMapPow {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (x : B) (n : ℕ) : f (x ^ n) = f x ^ n := map_pow f x n

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual Y×Y coordinate ring over A. -/
abbrev BothInfinityPairRing :=
  letI : Module A (YAffineRing W) :=
    @Algebra.toModule A (YAffineRing W)
      (inferInstance : CommSemiring A) (inferInstance : Semiring (YAffineRing W))
      (inferInstance : Algebra A (YAffineRing W))
  YAffineRing W ⊗[A] YAffineRing W

private instance bothInfinityPairRing_commRing : CommRing (BothInfinityPairRing W) :=
  Algebra.TensorProduct.instCommRing
    (R := A) (A := YAffineRing W) (B := YAffineRing W)

-- Dec 2 Mathlib: without this, `Localization.Away` over this ring takes its `CommMonoid` from
-- `OreLocalization.instCommMonoid` at every nesting level, and the kernel's instance check grows
-- exponentially with the depth; this keeps the next level's monoid one projection from `CommRing`.
private instance (priority := high) bothInfinityPairRing_commMonoid : CommMonoid (BothInfinityPairRing W) :=
  @CommRing.toCommMonoid _ (bothInfinityPairRing_commRing W)
private instance (priority := high) bothInfinityPairRing_ring : Ring (BothInfinityPairRing W) :=
  @CommRing.toRing _ (bothInfinityPairRing_commRing W)
private instance (priority := high) bothInfinityPairRing_commSemiring : CommSemiring (BothInfinityPairRing W) :=
  @CommRing.toCommSemiring _ (bothInfinityPairRing_commRing W)
private instance (priority := high) bothInfinityPairRing_semiring : Semiring (BothInfinityPairRing W) :=
  @CommSemiring.toSemiring _ (bothInfinityPairRing_commSemiring W)

private instance bothInfinityPairRing_algebra : Algebra A (BothInfinityPairRing W) :=
  Algebra.TensorProduct.instAlgebra
    (R := A) (A := YAffineRing W) (B := YAffineRing W)

def bothInfinityPairLeft : YAffineRing W →+* BothInfinityPairRing W :=
  Algebra.TensorProduct.includeLeftRingHom
    (R := A) (A := YAffineRing W) (B := YAffineRing W)

def bothInfinityPairRight : YAffineRing W →+* BothInfinityPairRing W :=
  (Algebra.TensorProduct.includeRight
    (R := A) (A := YAffineRing W) (B := YAffineRing W)).toRingHom

@[simp] theorem bothInfinityPairLeft_base (a : A) :
    bothInfinityPairLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      algebraMap A (BothInfinityPairRing W) a := rfl

@[simp] theorem bothInfinityPairRight_base (a : A) :
    bothInfinityPairRight W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      algebraMap A (BothInfinityPairRing W) a := by
  exact AlgHom.commutes
    (Algebra.TensorProduct.includeRight
      (R := A) (A := YAffineRing W) (B := YAffineRing W)) a

def bothInfinityInput : Fin 4 → BothInfinityPairRing W :=
  ![bothInfinityPairLeft W (affineU W), bothInfinityPairLeft W (affineV W),
    bothInfinityPairRight W (affineU W), bothInfinityPairRight W (affineV W)]

def bothInfinityA : BothInfinityPairRing W :=
  BothInfinityAlgebra.differenceDenominator (W.map (algebraMap A (BothInfinityPairRing W)))
    (bothInfinityInput W 0) (bothInfinityInput W 1) (bothInfinityInput W 3)

abbrev BothInfinityARing := Localization.Away (bothInfinityA W)

private instance bothInfinityARing_commRing : CommRing (BothInfinityARing W) :=
  inferInstanceAs (CommRing (Localization.Away (bothInfinityA W)))

-- Dec 2 Mathlib: without this, `Localization.Away` over this ring takes its `CommMonoid` from
-- `OreLocalization.instCommMonoid` at every nesting level, and the kernel's instance check grows
-- exponentially with the depth; this keeps the next level's monoid one projection from `CommRing`.
private instance (priority := high) bothInfinityARing_commMonoid : CommMonoid (BothInfinityARing W) :=
  @CommRing.toCommMonoid _ (bothInfinityARing_commRing W)
private instance (priority := high) bothInfinityARing_ring : Ring (BothInfinityARing W) :=
  @CommRing.toRing _ (bothInfinityARing_commRing W)
private instance (priority := high) bothInfinityARing_commSemiring : CommSemiring (BothInfinityARing W) :=
  @CommRing.toCommSemiring _ (bothInfinityARing_commRing W)
private instance (priority := high) bothInfinityARing_semiring : Semiring (BothInfinityARing W) :=
  @CommSemiring.toSemiring _ (bothInfinityARing_commSemiring W)

def bothInfinityABase : A →+* BothInfinityARing W :=
  (algebraMap (BothInfinityPairRing W) (BothInfinityARing W)).comp
    (algebraMap A (BothInfinityPairRing W))

def bothInfinityAInput (i : Fin 4) : BothInfinityARing W :=
  algebraMap (BothInfinityPairRing W) (BothInfinityARing W) (bothInfinityInput W i)

def bothInfinityAInv : BothInfinityARing W :=
  IsLocalization.Away.invSelf (S := BothInfinityARing W) (bothInfinityA W)

def bothInfinitySlope : BothInfinityARing W :=
  BothInfinityAlgebra.differenceNumerator (W.map (bothInfinityABase W))
    (bothInfinityAInput W 0) (bothInfinityAInput W 2) (bothInfinityAInput W 3) *
      bothInfinityAInv W

def bothInfinityD : BothInfinityARing W :=
  BothInfinityAlgebra.leadingDenominator (W.map (bothInfinityABase W)) (bothInfinitySlope W)

abbrev BothInfinityDRing := Localization.Away (bothInfinityD W)

private instance bothInfinityDRing_commRing : CommRing (BothInfinityDRing W) :=
  inferInstanceAs (CommRing (Localization.Away (bothInfinityD W)))

-- Dec 2 Mathlib: without this, `Localization.Away` over this ring takes its `CommMonoid` from
-- `OreLocalization.instCommMonoid` at every nesting level, and the kernel's instance check grows
-- exponentially with the depth; this keeps the next level's monoid one projection from `CommRing`.
private instance (priority := high) bothInfinityDRing_commMonoid : CommMonoid (BothInfinityDRing W) :=
  @CommRing.toCommMonoid _ (bothInfinityDRing_commRing W)
private instance (priority := high) bothInfinityDRing_ring : Ring (BothInfinityDRing W) :=
  @CommRing.toRing _ (bothInfinityDRing_commRing W)
private instance (priority := high) bothInfinityDRing_commSemiring : CommSemiring (BothInfinityDRing W) :=
  @CommRing.toCommSemiring _ (bothInfinityDRing_commRing W)
private instance (priority := high) bothInfinityDRing_semiring : Semiring (BothInfinityDRing W) :=
  @CommSemiring.toSemiring _ (bothInfinityDRing_commSemiring W)

def bothInfinityDBase : A →+* BothInfinityDRing W :=
  (algebraMap (BothInfinityARing W) (BothInfinityDRing W)).comp (bothInfinityABase W)

def bothInfinityDInput (i : Fin 4) : BothInfinityDRing W :=
  algebraMap (BothInfinityARing W) (BothInfinityDRing W) (bothInfinityAInput W i)

def bothInfinityDAInv : BothInfinityDRing W :=
  algebraMap (BothInfinityARing W) (BothInfinityDRing W) (bothInfinityAInv W)

def bothInfinityDInv : BothInfinityDRing W :=
  IsLocalization.Away.invSelf (S := BothInfinityDRing W) (bothInfinityD W)

private theorem bothInfinityAInv_spec :
    BothInfinityAlgebra.differenceDenominator (W.map (bothInfinityDBase W))
        (bothInfinityDInput W 0) (bothInfinityDInput W 1) (bothInfinityDInput W 3) *
      bothInfinityDAInv W = 1 := by
  have h := congrArg (algebraMap (BothInfinityARing W) (BothInfinityDRing W))
    (IsLocalization.Away.mul_invSelf (S := BothInfinityARing W) (bothInfinityA W))
  simpa only [bothInfinityA, bothInfinityDInput, bothInfinityAInput, bothInfinityDAInv,
    bothInfinityDBase, bothInfinityABase, bothInfinityAInv,
    BothInfinityAlgebra.differenceDenominator, WeierstrassCurve.map,
    RingHom.comp_apply, RingHom.map_add, RingHom.map_sub, RingHom.map_mul, bothInfinityMapPow, RingHom.map_one] using h

private theorem bothInfinityDInv_spec :
    BothInfinityAlgebra.leadingDenominator (W.map (bothInfinityDBase W))
        (BothInfinityAlgebra.differenceNumerator (W.map (bothInfinityDBase W))
          (bothInfinityDInput W 0) (bothInfinityDInput W 2) (bothInfinityDInput W 3) *
            bothInfinityDAInv W) * bothInfinityDInv W = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := BothInfinityDRing W) (bothInfinityD W)
  simpa only [bothInfinityD, bothInfinitySlope, bothInfinityDInput, bothInfinityDAInv,
    bothInfinityDBase, bothInfinityDInv, BothInfinityAlgebra.leadingDenominator,
    BothInfinityAlgebra.differenceNumerator, WeierstrassCurve.map,
    RingHom.comp_apply, RingHom.map_add, RingHom.map_sub, RingHom.map_mul, bothInfinityMapPow, RingHom.map_one] using h

private def bothInfinityDLeft : YAffineRing W →+* BothInfinityDRing W :=
  ((algebraMap (BothInfinityARing W) (BothInfinityDRing W)).comp
    (algebraMap (BothInfinityPairRing W) (BothInfinityARing W))).comp (bothInfinityPairLeft W)

private def bothInfinityDRight : YAffineRing W →+* BothInfinityDRing W :=
  ((algebraMap (BothInfinityARing W) (BothInfinityDRing W)).comp
    (algebraMap (BothInfinityPairRing W) (BothInfinityARing W))).comp (bothInfinityPairRight W)

private theorem bothInfinityDLeft_equation :
    (W.map (bothInfinityDBase W)).toProjective.Equation
      ![bothInfinityDInput W 0, 1, bothInfinityDInput W 1] := by
  have h := yCoordinateRing_equation_map W (K := BothInfinityDRing W) (bothInfinityDLeft W)
  have hb : (bothInfinityDLeft W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) =
      bothInfinityDBase W := by
    ext a
    simp only [bothInfinityDLeft, RingHom.comp_apply, bothInfinityPairLeft_base]
    rfl
  rw [hb] at h
  exact h

private theorem bothInfinityDRight_equation :
    (W.map (bothInfinityDBase W)).toProjective.Equation
      ![bothInfinityDInput W 2, 1, bothInfinityDInput W 3] := by
  have h := yCoordinateRing_equation_map W (K := BothInfinityDRing W) (bothInfinityDRight W)
  have hb : (bothInfinityDRight W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) =
      bothInfinityDBase W := by
    ext a
    simp only [bothInfinityDRight, RingHom.comp_apply, bothInfinityPairRight_base]
    rfl
  rw [hb] at h
  exact h

def bothInfinityCoordinates : Fin 3 → BothInfinityDRing W :=
  BothInfinityAlgebra.coordinates (W.map (bothInfinityDBase W))
    (bothInfinityDInput W 0) (bothInfinityDInput W 1)
    (bothInfinityDInput W 2) (bothInfinityDInput W 3)
    (bothInfinityDAInv W) (bothInfinityDInv W)

theorem bothInfinityCoordinates_equation :
    (W.map (bothInfinityDBase W)).toProjective.Equation (bothInfinityCoordinates W) :=
  BothInfinityAlgebra.coordinates_equation _ _ _ _ _ _ _
    (bothInfinityDLeft_equation W) (bothInfinityDRight_equation W)
    (bothInfinityAInv_spec W) (bothInfinityDInv_spec W)

/-- The final principal open inverts the actual homogeneous output Y. -/
abbrev BothInfinityRing := Localization.Away (bothInfinityCoordinates W 1)

private instance bothInfinityRing_commRing : CommRing (BothInfinityRing W) :=
  inferInstanceAs (CommRing (Localization.Away (bothInfinityCoordinates W 1)))

-- Dec 2 Mathlib: without this, `Localization.Away` over this ring takes its `CommMonoid` from
-- `OreLocalization.instCommMonoid` at every nesting level, and the kernel's instance check grows
-- exponentially with the depth; this keeps the next level's monoid one projection from `CommRing`.
private instance (priority := high) bothInfinityRing_commMonoid : CommMonoid (BothInfinityRing W) :=
  @CommRing.toCommMonoid _ (bothInfinityRing_commRing W)
private instance (priority := high) bothInfinityRing_ring : Ring (BothInfinityRing W) :=
  @CommRing.toRing _ (bothInfinityRing_commRing W)
private instance (priority := high) bothInfinityRing_commSemiring : CommSemiring (BothInfinityRing W) :=
  @CommRing.toCommSemiring _ (bothInfinityRing_commRing W)
private instance (priority := high) bothInfinityRing_semiring : Semiring (BothInfinityRing W) :=
  @CommSemiring.toSemiring _ (bothInfinityRing_commSemiring W)

def bothInfinityBaseMap : A →+* BothInfinityRing W :=
  (algebraMap (BothInfinityDRing W) (BothInfinityRing W)).comp (bothInfinityDBase W)

def bothInfinityOutput (i : Fin 3) : BothInfinityRing W :=
  algebraMap (BothInfinityDRing W) (BothInfinityRing W) (bothInfinityCoordinates W i) *
    IsLocalization.Away.invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1)

theorem bothInfinityOutput_relation :
    (yPolynomial W).eval₂
      (Polynomial.eval₂RingHom (bothInfinityBaseMap W) (bothInfinityOutput W 0))
      (bothInfinityOutput W 2) = 0 := by
  have hmap := WeierstrassCurve.Projective.Equation.map
    (W' := (W.map (bothInfinityDBase W)).toProjective) (P := bothInfinityCoordinates W)
    (algebraMap (BothInfinityDRing W) (BothInfinityRing W))
    (bothInfinityCoordinates_equation W)
  have hm : (W.map (bothInfinityBaseMap W)).toProjective.Equation
      (fun i => algebraMap (BothInfinityDRing W) (BothInfinityRing W)
        (bothInfinityCoordinates W i)) := by
    simpa only [WeierstrassCurve.toProjective, WeierstrassCurve.map_map,
      bothInfinityBaseMap] using! hmap
  have hs : (W.map (bothInfinityBaseMap W)).toProjective.Equation
      (bothInfinityOutput W) := by
    rw [WeierstrassCurve.Projective.equation_iff] at hm ⊢
    dsimp only [bothInfinityOutput]
    linear_combination
      (IsLocalization.Away.invSelf (S := BothInfinityRing W)
        (bothInfinityCoordinates W 1)) ^ 3 * hm
  have hcoords : bothInfinityOutput W = ![bothInfinityOutput W 0, 1, bothInfinityOutput W 2] := by
    ext i
    fin_cases i
    · rfl
    · exact IsLocalization.Away.mul_invSelf (S := BothInfinityRing W)
        (bothInfinityCoordinates W 1)
    · rfl
  rw [hcoords, WeierstrassCurve.Projective.equation_iff] at hs
  simpa [Polynomial.eval₂_pow, yPolynomial, yDehomogenize,
    WeierstrassCurve.Projective.polynomial, WeierstrassCurve.map,
    WeierstrassCurve.Projective.fin3_def_ext] using hs

/-- The actual map from the original Y-chart quotient. -/
def bothInfinitySumRingHom : YAffineRing W →+* BothInfinityRing W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (bothInfinityBaseMap W) (bothInfinityOutput W 0))
    (bothInfinityOutput W 2) (bothInfinityOutput_relation W)

@[simp] theorem bothInfinitySumRingHom_U :
    bothInfinitySumRingHom W (affineU W) = bothInfinityOutput W 0 := by
  change AdjoinRoot.lift _ _ (bothInfinityOutput_relation W)
    (AdjoinRoot.of (yPolynomial W) Polynomial.X) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem bothInfinitySumRingHom_V :
    bothInfinitySumRingHom W (affineV W) = bothInfinityOutput W 2 := by
  change AdjoinRoot.lift _ _ (bothInfinityOutput_relation W)
    (AdjoinRoot.root (yPolynomial W)) = _
  exact AdjoinRoot.lift_root _

@[simp] theorem bothInfinitySumRingHom_base (a : A) :
    bothInfinitySumRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = bothInfinityBaseMap W a := by
  change AdjoinRoot.lift _ _ (bothInfinityOutput_relation W)
    (AdjoinRoot.of (yPolynomial W) (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private def bothInfinityPairInclusion :
    pullback (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))))
        (Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (inputYChartInclusion W) (inputYChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (inputYChartInclusion_over W).symm)

private instance bothInfinityPairInclusion_isOpenImmersion :
    IsOpenImmersion (bothInfinityPairInclusion W) := by
  dsimp only [bothInfinityPairInclusion]
  infer_instance

def bothInfinityPairOpenInclusion : Spec (CommRingCat.of (BothInfinityPairRing W)) ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  (pullbackSpecIso A (YAffineRing W) (YAffineRing W)).inv ≫ bothInfinityPairInclusion W

instance bothInfinityPairOpenInclusion_isOpenImmersion :
    IsOpenImmersion (bothInfinityPairOpenInclusion W) := by
  dsimp only [bothInfinityPairOpenInclusion]
  infer_instance

@[reassoc] theorem bothInfinityPairOpenInclusion_fst :
    bothInfinityPairOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (bothInfinityPairLeft W)) ≫ inputYChartInclusion W := by
  simp only [bothInfinityPairOpenInclusion, bothInfinityPairInclusion, pullback.map,
    Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc] <;> rfl

@[reassoc] theorem bothInfinityPairOpenInclusion_snd :
    bothInfinityPairOpenInclusion W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (bothInfinityPairRight W)) ≫ inputYChartInclusion W := by
  simp only [bothInfinityPairOpenInclusion, bothInfinityPairInclusion, pullback.map,
    Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc] <;> rfl

def bothInfinityScheme : Scheme := Spec (CommRingCat.of (BothInfinityRing W))

/-- The three explicit principal opens embed in the actual relative square. -/
def bothInfinityOpenInclusion : bothInfinityScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  Spec.map (CommRingCat.ofHom (algebraMap (BothInfinityDRing W) (BothInfinityRing W))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (BothInfinityARing W) (BothInfinityDRing W))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (BothInfinityPairRing W) (BothInfinityARing W))) ≫
        bothInfinityPairOpenInclusion W

instance bothInfinityOpenInclusion_isOpenImmersion :
    IsOpenImmersion (bothInfinityOpenInclusion W) := by
  dsimp only [bothInfinityOpenInclusion]
  infer_instance

@[reassoc] theorem bothInfinityOpenInclusion_over :
    bothInfinityOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W = Spec.map (CommRingCat.ofHom (bothInfinityBaseMap W)) := by
  simp only [bothInfinityOpenInclusion, Category.assoc,
    bothInfinityPairOpenInclusion_fst_assoc, inputYChartInclusion_over]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  rfl

def bothInfinitySum : bothInfinityScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (bothInfinitySumRingHom W)) ≫ inputYChartInclusion W

@[reassoc] theorem bothInfinitySum_over :
    bothInfinitySum W ≫ structureMorphism W =
      bothInfinityOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W := by
  rw [bothInfinityOpenInclusion_over]
  simp only [bothInfinitySum, Category.assoc, inputYChartInclusion_over]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact bothInfinitySumRingHom_base W

/-! ## The actual origin pair lies in the constructed open -/

private theorem yOrigin_relation :
    (yPolynomial W).eval₂ (Polynomial.eval₂RingHom (RingHom.id A) 0) 0 = 0 := by
  simp [yPolynomial, yDehomogenize, WeierstrassCurve.Projective.polynomial]
  rw [← Polynomial.C_pow, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]
  rfl

def yOriginRingHom : YAffineRing W →+* A :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (RingHom.id A) 0) 0 (yOrigin_relation W)

@[simp] theorem yOriginRingHom_U : yOriginRingHom W (affineU W) = 0 := by
  change AdjoinRoot.lift _ _ (yOrigin_relation W)
    (AdjoinRoot.of (yPolynomial W) Polynomial.X) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem yOriginRingHom_V : yOriginRingHom W (affineV W) = 0 := by
  change AdjoinRoot.lift _ _ (yOrigin_relation W) (AdjoinRoot.root (yPolynomial W)) = _
  exact AdjoinRoot.lift_root _

@[simp] theorem yOriginRingHom_base (a : A) :
    yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = a := by
  change AdjoinRoot.lift _ _ (yOrigin_relation W)
    (AdjoinRoot.of (yPolynomial W) (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private def yOriginAlgHom : YAffineRing W →ₐ[A] A where
  __ := yOriginRingHom W
  commutes' := yOriginRingHom_base W

def bothInfinityOriginPairRingHom : BothInfinityPairRing W →+* A :=
  (Algebra.TensorProduct.lift (yOriginAlgHom W) (yOriginAlgHom W)
    (fun _ _ => mul_comm _ _)).toRingHom

@[simp] theorem bothInfinityOriginPairRingHom_left (r : YAffineRing W) :
    bothInfinityOriginPairRingHom W (bothInfinityPairLeft W r) = yOriginRingHom W r := by
  change Algebra.TensorProduct.lift (yOriginAlgHom W) (yOriginAlgHom W)
    (fun _ _ => mul_comm _ _) (r ⊗ₜ[A] 1) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

@[simp] theorem bothInfinityOriginPairRingHom_right (r : YAffineRing W) :
    bothInfinityOriginPairRingHom W (bothInfinityPairRight W r) = yOriginRingHom W r := by
  change Algebra.TensorProduct.lift (yOriginAlgHom W) (yOriginAlgHom W)
    (fun _ _ => mul_comm _ _) (1 ⊗ₜ[A] r) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

@[simp] theorem bothInfinityOriginPairRingHom_base (a : A) :
    bothInfinityOriginPairRingHom W (algebraMap A (BothInfinityPairRing W) a) = a := by
  change bothInfinityOriginPairRingHom W
    (bothInfinityPairLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = _
  rw [bothInfinityOriginPairRingHom_left, yOriginRingHom_base]

@[simp] theorem bothInfinityOriginPairRingHom_input (i : Fin 4) :
    bothInfinityOriginPairRingHom W (bothInfinityInput W i) = 0 := by
  fin_cases i <;> simp [bothInfinityInput]

@[simp] theorem bothInfinityOriginPairRingHom_A :
    bothInfinityOriginPairRingHom W (bothInfinityA W) = 1 := by
  simp [bothInfinityA, BothInfinityAlgebra.differenceDenominator]

/-- The first denominator is genuinely one along the origin section. -/
def bothInfinityOriginA : BothInfinityARing W →+* A :=
  Localization.awayLift (bothInfinityOriginPairRingHom W) (bothInfinityA W)
    (by rw [bothInfinityOriginPairRingHom_A]; exact isUnit_one)

@[simp] theorem bothInfinityOriginA_pair (r : BothInfinityPairRing W) :
    bothInfinityOriginA W (algebraMap (BothInfinityPairRing W) (BothInfinityARing W) r) =
      bothInfinityOriginPairRingHom W r := by
  exact IsLocalization.Away.lift_eq (bothInfinityA W)
    (by rw [bothInfinityOriginPairRingHom_A]; exact isUnit_one) r

@[simp] theorem bothInfinityOriginA_input (i : Fin 4) :
    bothInfinityOriginA W (bothInfinityAInput W i) = 0 := by
  simp [bothInfinityAInput]

@[simp] theorem bothInfinityOriginA_inv : bothInfinityOriginA W (bothInfinityAInv W) = 1 := by
  have h := congrArg (bothInfinityOriginA W)
    (IsLocalization.Away.mul_invSelf (S := BothInfinityARing W) (bothInfinityA W))
  simpa only [map_mul, bothInfinityOriginA_pair, bothInfinityOriginPairRingHom_A,
    one_mul, map_one, bothInfinityAInv] using h

@[simp] theorem bothInfinityOriginA_slope : bothInfinityOriginA W (bothInfinitySlope W) = 0 := by
  simp only [bothInfinitySlope, BothInfinityAlgebra.differenceNumerator, RingHom.map_mul,
    RingHom.map_add, RingHom.map_sub, bothInfinityMapPow, bothInfinityOriginA_input, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]

@[simp] theorem bothInfinityOriginA_D : bothInfinityOriginA W (bothInfinityD W) = 1 := by
  simp only [bothInfinityD, BothInfinityAlgebra.leadingDenominator, RingHom.map_add, RingHom.map_mul,
    bothInfinityMapPow, RingHom.map_one, bothInfinityOriginA_slope, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]

/-- The second denominator is also genuinely one along the origin section. -/
def bothInfinityOriginD : BothInfinityDRing W →+* A :=
  Localization.awayLift (bothInfinityOriginA W) (bothInfinityD W)
    (by rw [bothInfinityOriginA_D]; exact isUnit_one)

@[simp] theorem bothInfinityOriginD_A (r : BothInfinityARing W) :
    bothInfinityOriginD W (algebraMap (BothInfinityARing W) (BothInfinityDRing W) r) =
      bothInfinityOriginA W r := by
  exact IsLocalization.Away.lift_eq (bothInfinityD W)
    (by rw [bothInfinityOriginA_D]; exact isUnit_one) r

@[simp] theorem bothInfinityOriginD_input (i : Fin 4) :
    bothInfinityOriginD W (bothInfinityDInput W i) = 0 := by
  simp [bothInfinityDInput]

@[simp] theorem bothInfinityOriginD_Ainv : bothInfinityOriginD W (bothInfinityDAInv W) = 1 := by
  simp [bothInfinityDAInv]

@[simp] theorem bothInfinityOriginD_inv : bothInfinityOriginD W (bothInfinityDInv W) = 1 := by
  have h := congrArg (bothInfinityOriginD W)
    (IsLocalization.Away.mul_invSelf (S := BothInfinityDRing W) (bothInfinityD W))
  simpa only [map_mul, bothInfinityOriginD_A, bothInfinityOriginA_D,
    one_mul, map_one, bothInfinityDInv] using h

/-- The homogeneous output on the entire base section is [0:-1:0]. -/
theorem bothInfinityOriginD_coordinates (i : Fin 3) :
    bothInfinityOriginD W (bothInfinityCoordinates W i) = ![0,-1,0] i := by
  fin_cases i <;>
    simp [bothInfinityCoordinates, BothInfinityAlgebra.coordinates,
      BothInfinityAlgebra.differenceNumerator, BothInfinityAlgebra.quadraticCoefficient]

/-- Output Y is -1 on the origin pair, so the final open contains it. -/
def bothInfinityOriginRingHom : BothInfinityRing W →+* A :=
  Localization.awayLift (bothInfinityOriginD W) (bothInfinityCoordinates W 1)
    (by rw [bothInfinityOriginD_coordinates]; exact isUnit_neg_one)

@[simp] theorem bothInfinityOriginRingHom_D (r : BothInfinityDRing W) :
    bothInfinityOriginRingHom W (algebraMap (BothInfinityDRing W) (BothInfinityRing W) r) =
      bothInfinityOriginD W r := by
  exact IsLocalization.Away.lift_eq (bothInfinityCoordinates W 1)
    (by rw [bothInfinityOriginD_coordinates]; exact isUnit_neg_one) r

@[simp] theorem bothInfinityOriginRingHom_base (a : A) :
    bothInfinityOriginRingHom W (bothInfinityBaseMap W a) = a := by
  simp [bothInfinityBaseMap, bothInfinityDBase, bothInfinityABase]

@[simp] theorem bothInfinityOriginRingHom_U :
    bothInfinityOriginRingHom W (bothInfinityOutput W 0) = 0 := by
  simp [bothInfinityOutput, bothInfinityOriginD_coordinates]

@[simp] theorem bothInfinityOriginRingHom_V :
    bothInfinityOriginRingHom W (bothInfinityOutput W 2) = 0 := by
  simp [bothInfinityOutput, bothInfinityOriginD_coordinates]

theorem bothInfinityOriginRingHom_sum :
    (bothInfinityOriginRingHom W).comp (bothInfinitySumRingHom W) = yOriginRingHom W := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change bothInfinityOriginRingHom W
        (bothInfinitySumRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
          yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)
      simp
    · change bothInfinityOriginRingHom W (bothInfinitySumRingHom W (affineU W)) =
        yOriginRingHom W (affineU W)
      simp
  · change bothInfinityOriginRingHom W (bothInfinitySumRingHom W (affineV W)) =
      yOriginRingHom W (affineV W)
    simp

/-- The original cubic's Y-chart point [0:1:0], over the whole base. -/
def yOriginSection : Spec (CommRingCat.of A) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (yOriginRingHom W)) ≫ inputYChartInclusion W

@[reassoc] theorem yOriginSection_over :
    yOriginSection W ≫ structureMorphism W = 𝟙 (Spec (CommRingCat.of A)) := by
  simp only [yOriginSection, Category.assoc, inputYChartInclusion_over, ← Spec.map_comp]
  have h : (yOriginRingHom W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) = RingHom.id A :=
    RingHom.ext (yOriginRingHom_base W)
  change Spec.map (CommRingCat.ofHom ((yOriginRingHom W).comp
    ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)))) = _
  rw [h]
  exact Spec.map_id _

def bothInfinityOriginLift : Spec (CommRingCat.of A) ⟶ bothInfinityScheme W :=
  Spec.map (CommRingCat.ofHom (bothInfinityOriginRingHom W))

/-- The origin lift has the actual origin as its first input. -/
@[reassoc] theorem bothInfinityOriginLift_fst :
    bothInfinityOriginLift W ≫ bothInfinityOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) = yOriginSection W := by
  simp only [bothInfinityOriginLift, bothInfinityOpenInclusion, yOriginSection, Category.assoc,
    bothInfinityPairOpenInclusion_fst]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change bothInfinityOriginRingHom W (algebraMap (BothInfinityDRing W) (BothInfinityRing W)
    (algebraMap (BothInfinityARing W) (BothInfinityDRing W)
      (algebraMap (BothInfinityPairRing W) (BothInfinityARing W)
        (bothInfinityPairLeft W r)))) = yOriginRingHom W r
  simp

/-- The origin lift has the actual origin as its second input. -/
@[reassoc] theorem bothInfinityOriginLift_snd :
    bothInfinityOriginLift W ≫ bothInfinityOpenInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) = yOriginSection W := by
  simp only [bothInfinityOriginLift, bothInfinityOpenInclusion, yOriginSection, Category.assoc,
    bothInfinityPairOpenInclusion_snd]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change bothInfinityOriginRingHom W (algebraMap (BothInfinityDRing W) (BothInfinityRing W)
    (algebraMap (BothInfinityARing W) (BothInfinityDRing W)
      (algebraMap (BothInfinityPairRing W) (BothInfinityARing W)
        (bothInfinityPairRight W r)))) = yOriginRingHom W r
  simp

/-- The actual ordered pair of origin sections in the relative product. -/
def bothInfinityOriginPair : Spec (CommRingCat.of A) ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  pullback.lift (yOriginSection W) (yOriginSection W) rfl

/-- The actual (O,O) section factors through the constructed open immersion. -/
theorem bothInfinityOriginLift_factor :
    bothInfinityOriginLift W ≫ bothInfinityOpenInclusion W = bothInfinityOriginPair W := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, bothInfinityOriginPair, pullback.lift_fst] using!
      bothInfinityOriginLift_fst W
  · simpa only [Category.assoc, bothInfinityOriginPair, pullback.lift_snd] using!
      bothInfinityOriginLift_snd W

/-- Scheme-level specialization: the constructed addition sends (O,O) to O. -/
@[reassoc] theorem bothInfinityOriginLift_sum :
    bothInfinityOriginLift W ≫ bothInfinitySum W = yOriginSection W := by
  simp only [bothInfinityOriginLift, bothInfinitySum, yOriginSection, ← Category.assoc,
    ← Spec.map_comp]
  have h := bothInfinityOriginRingHom_sum W
  change Spec.map (CommRingCat.ofHom ((bothInfinityOriginRingHom W).comp
    (bothInfinitySumRingHom W))) ≫ _ = _
  rw [h]

end VasiuICM.WeierstrassCubic
