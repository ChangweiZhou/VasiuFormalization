import RequestProject.Vasiu.WeierstrassCubicChartInverse
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination

/-! # The actual secant chart of the relative Weierstrass addition law

For the existing affine coordinate ring `B`, this constructs the open subscheme
`Spec (B ⊗[A] B)[1/(x₁ - x₂)]` of the actual projective cubic's relative square.
The secant formula defines a morphism from this open subscheme to the actual
projective cubic. Both the coordinate formula and compatibility with the
original structure morphism are proved over an arbitrary commutative ring.

This is one open chart. It does not assert coverage by addition charts,
compatibility with tangent or infinity charts, gluing, or any group law.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-! The ring calculation uses only the explicitly supplied inverse of the
coordinate difference. In particular, no field or reducedness hypothesis is
used, including when the localization is the zero ring. -/

private theorem cubic_third_root {R : Type*} [CommRing R]
    (b c k x₁ x₂ u : R)
    (h₁ : -x₁ ^ 3 + b * x₁ ^ 2 + c * x₁ + k = 0)
    (h₂ : -x₂ ^ 3 + b * x₂ ^ 2 + c * x₂ + k = 0)
    (hu : u * (x₁ - x₂) = 1) :
    -(b - x₁ - x₂) ^ 3 + b * (b - x₁ - x₂) ^ 2 +
      c * (b - x₁ - x₂) + k = 0 := by
  have hd : (x₁ - x₂) *
      (-x₁ ^ 2 - x₁ * x₂ - x₂ ^ 2 + b * (x₁ + x₂) + c) = 0 := by
    linear_combination h₁ - h₂
  have hc₀ : -x₁ ^ 2 - x₁ * x₂ - x₂ ^ 2 + b * (x₁ + x₂) + c = 0 := by
    calc
      _ = (u * (x₁ - x₂)) *
          (-x₁ ^ 2 - x₁ * x₂ - x₂ ^ 2 + b * (x₁ + x₂) + c) := by
        rw [hu, one_mul]
      _ = u * ((x₁ - x₂) *
          (-x₁ ^ 2 - x₁ * x₂ - x₂ ^ 2 + b * (x₁ + x₂) + c)) := by ring
      _ = 0 := by rw [hd, mul_zero]
  have hc : c = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - b * (x₁ + x₂) := by
    linear_combination hc₀
  have hk : k = x₁ * x₂ * (b - x₁ - x₂) := by
    linear_combination h₁ - x₁ * hc₀
  rw [hc, hk]
  ring

private theorem equation_secant_of_inverse {R : Type*} [CommRing R]
    (V : WeierstrassCurve R) (x₁ x₂ y₁ y₂ u : R)
    (h₁ : V.toAffine.Equation x₁ y₁) (h₂ : V.toAffine.Equation x₂ y₂)
    (hu : u * (x₁ - x₂) = 1) :
    V.toAffine.Equation
      (V.toAffine.addX x₁ x₂ ((y₁ - y₂) * u))
      (V.toAffine.addY x₁ x₂ y₁ ((y₁ - y₂) * u)) := by
  let ℓ : R := (y₁ - y₂) * u
  let b : R := ℓ ^ 2 + V.a₁ * ℓ - V.a₂
  let c : R := -(2 * x₁ * ℓ ^ 2 +
    (V.a₁ * x₁ - 2 * y₁ - V.a₃) * ℓ + (-V.a₁ * y₁ + V.a₄))
  let k : R := -(-x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + V.a₃ * x₁) * ℓ -
    (y₁ ^ 2 + V.a₃ * y₁ - V.a₆))
  have heval (t : R) : (V.toAffine.addPolynomial x₁ y₁ ℓ).eval t =
      (ℓ * (t - x₁) + y₁) ^ 2 + V.a₁ * t * (ℓ * (t - x₁) + y₁) +
        V.a₃ * (ℓ * (t - x₁) + y₁) -
          (t ^ 3 + V.a₂ * t ^ 2 + V.a₄ * t + V.a₆) := by
    simp only [WeierstrassCurve.Affine.addPolynomial,
      WeierstrassCurve.Affine.linePolynomial, WeierstrassCurve.Affine.polynomial,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hnormal (t : R) : (V.toAffine.addPolynomial x₁ y₁ ℓ).eval t =
      -t ^ 3 + b * t ^ 2 + c * t + k := by
    rw [WeierstrassCurve.Affine.addPolynomial_eq]
    simp only [Cubic.toPoly, Polynomial.eval_neg, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    dsimp [b, c, k]
    ring
  have hline : ℓ * (x₂ - x₁) + y₁ = y₂ := by
    dsimp [ℓ]
    linear_combination -(y₁ - y₂) * hu
  have hp₁ : -x₁ ^ 3 + b * x₁ ^ 2 + c * x₁ + k = 0 := by
    rw [← hnormal, heval]
    simpa only [sub_self, mul_zero, zero_add] using!
      (WeierstrassCurve.Affine.equation_iff' x₁ y₁).mp h₁
  have hp₂ : -x₂ ^ 3 + b * x₂ ^ 2 + c * x₂ + k = 0 := by
    rw [← hnormal, heval, hline]
    exact (WeierstrassCurve.Affine.equation_iff' x₂ y₂).mp h₂
  change V.toAffine.Equation (V.toAffine.addX x₁ x₂ ℓ)
    (V.toAffine.negY (V.toAffine.addX x₁ x₂ ℓ) (V.toAffine.negAddY x₁ x₂ y₁ ℓ))
  apply (WeierstrassCurve.Affine.equation_neg _ _).mpr
  rw [WeierstrassCurve.Affine.equation_add_iff, hnormal]
  change -(b - x₁ - x₂) ^ 3 + b * (b - x₁ - x₂) ^ 2 +
    c * (b - x₁ - x₂) + k = 0
  exact cubic_third_root b c k x₁ x₂ u hp₁ hp₂ hu

private theorem affine_equation_of_ringHom {R : Type*} [CommRing R]
    (f : AffineCoordinateRing W →+* R) :
    (W.map (f.comp (algebraMap A (AffineCoordinateRing W)))).toAffine.Equation
      (f (affineX W)) (f (affineY W)) := by
  have he : Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (f.comp (algebraMap A (AffineCoordinateRing W)))
        (f (affineX W))) (f (affineY W)) =
      f.comp (affineQuotientMap W) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] <;> rfl
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, affineX]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, affineY]
  change (W.map _).toAffine.polynomial.evalEval _ _ = 0
  rw [WeierstrassCurve.Affine.map_polynomial, ← Polynomial.eval₂_eval₂RingHom_apply]
  change (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (f.comp (algebraMap A (AffineCoordinateRing W)))
      (f (affineX W))) (f (affineY W))) W.toAffine.polynomial = 0
  rw [he]
  have hq : affineQuotientMap W W.toAffine.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change f (affineQuotientMap W W.toAffine.polynomial) = 0
  rw [hq, map_zero]

/-- The ring of the actual affine chart's relative square. -/
abbrev SecantPairRing :=
  letI : Module A (AffineCoordinateRing W) :=
    @Algebra.toModule A (AffineCoordinateRing W)
      (inferInstance : CommSemiring A) (inferInstance : Semiring (AffineCoordinateRing W))
      (inferInstance : Algebra A (AffineCoordinateRing W))
  AffineCoordinateRing W ⊗[A] AffineCoordinateRing W

private instance secantPairRing_commRing : CommRing (SecantPairRing W) :=
  Algebra.TensorProduct.instCommRing
    (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W)

private instance secantPairRing_algebra : Algebra A (SecantPairRing W) :=
  Algebra.TensorProduct.instAlgebra
    (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W)

/-- The coordinate difference whose principal open is the secant chart. -/
def secantDifference : SecantPairRing W :=
  Algebra.TensorProduct.includeLeftRingHom (affineX W) -
    Algebra.TensorProduct.includeRight (affineX W)

/-- The coordinate ring of the open chart where the two X coordinates differ by a unit. -/
abbrev SecantRing := Localization.Away (secantDifference W)

/-- The original base map into the secant chart. -/
def secantBaseMap : A →+* SecantRing W :=
  (algebraMap (SecantPairRing W) (SecantRing W)).comp (algebraMap A (SecantPairRing W))

/-- The first universal affine point on the secant chart, as a ring map. -/
def secantLeft : AffineCoordinateRing W →+* SecantRing W :=
  (algebraMap (SecantPairRing W) (SecantRing W)).comp
    (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W))

/-- The second universal affine point on the secant chart, as a ring map. -/
def secantRight : AffineCoordinateRing W →+* SecantRing W :=
  (algebraMap (SecantPairRing W) (SecantRing W)).comp
    (Algebra.TensorProduct.includeRight
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W)).toRingHom

@[simp] theorem secantLeft_base (a : A) :
    secantLeft W (algebraMap A (AffineCoordinateRing W) a) = secantBaseMap W a := rfl

@[simp] theorem secantRight_base (a : A) :
    secantRight W (algebraMap A (AffineCoordinateRing W) a) = secantBaseMap W a := by
  change algebraMap (SecantPairRing W) (SecantRing W)
      (Algebra.TensorProduct.includeRight
        (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W)
        (algebraMap A (AffineCoordinateRing W) a)) =
    algebraMap (SecantPairRing W) (SecantRing W) (algebraMap A (SecantPairRing W) a)
  rw [AlgHom.commutes]

/-- The inverse of the actual universal coordinate difference. -/
def secantInverse : SecantRing W :=
  IsLocalization.Away.invSelf (S := SecantRing W) (secantDifference W)

theorem secantInverse_mul_difference :
    secantInverse W * (secantLeft W (affineX W) - secantRight W (affineX W)) = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := SecantRing W) (secantDifference W)
  change algebraMap (SecantPairRing W) (SecantRing W) (secantDifference W) *
    secantInverse W = 1 at h
  have hsub := RingHom.map_sub (α := SecantPairRing W) (β := SecantRing W)
    (algebraMap (SecantPairRing W) (SecantRing W))
    (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) (affineX W))
    (Algebra.TensorProduct.includeRight
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) (affineX W))
  change algebraMap (SecantPairRing W) (SecantRing W) (secantDifference W) =
    secantLeft W (affineX W) - secantRight W (affineX W) at hsub
  rw [hsub] at h
  exact (mul_comm (secantInverse W)
    (secantLeft W (affineX W) - secantRight W (affineX W))).trans h

/-- The universal secant slope. -/
def secantSlope : SecantRing W :=
  (secantLeft W (affineY W) - secantRight W (affineY W)) * secantInverse W

/-- The X coordinate prescribed by the secant formula. -/
def secantSumX : SecantRing W :=
  (W.map (secantBaseMap W)).toAffine.addX
    (secantLeft W (affineX W)) (secantRight W (affineX W)) (secantSlope W)

/-- The Y coordinate prescribed by the secant formula, including final negation. -/
def secantSumY : SecantRing W :=
  (W.map (secantBaseMap W)).toAffine.addY
    (secantLeft W (affineX W)) (secantRight W (affineX W))
    (secantLeft W (affineY W)) (secantSlope W)

/-- The actual secant coordinates satisfy the base changed Weierstrass equation. -/
theorem secantSum_equation :
    (W.map (secantBaseMap W)).toAffine.Equation (secantSumX W) (secantSumY W) := by
  have hl : (secantLeft W).comp (algebraMap A (AffineCoordinateRing W)) =
      secantBaseMap W := RingHom.ext (secantLeft_base W)
  have hr : (secantRight W).comp (algebraMap A (AffineCoordinateRing W)) =
      secantBaseMap W := RingHom.ext (secantRight_base W)
  have h₁ := affine_equation_of_ringHom W (secantLeft W)
  have h₂ := affine_equation_of_ringHom W (secantRight W)
  rw [hl] at h₁
  rw [hr] at h₂
  exact equation_secant_of_inverse (W.map (secantBaseMap W))
    (secantLeft W (affineX W)) (secantRight W (affineX W))
    (secantLeft W (affineY W)) (secantRight W (affineY W))
    (secantInverse W) h₁ h₂ (secantInverse_mul_difference W)

private theorem secantSum_relation :
    W.toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (secantBaseMap W) (secantSumX W)) (secantSumY W) = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply,
    ← WeierstrassCurve.Affine.map_polynomial]
  exact secantSum_equation W

/-- The actual coordinate-ring map for the secant sum, descending through the cubic equation. -/
def secantSumRingHom : AffineCoordinateRing W →+* SecantRing W :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (secantBaseMap W) (secantSumX W))
    (secantSumY W) (secantSum_relation W)

@[simp] theorem secantSumRingHom_X :
    secantSumRingHom W (affineX W) = secantSumX W := by
  change AdjoinRoot.lift _ _ (secantSum_relation W)
    (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = secantSumX W
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem secantSumRingHom_Y :
    secantSumRingHom W (affineY W) = secantSumY W := by
  change AdjoinRoot.lift _ _ (secantSum_relation W)
    (AdjoinRoot.root W.toAffine.polynomial) = secantSumY W
  exact AdjoinRoot.lift_root _

@[simp] theorem secantSumRingHom_base (a : A) :
    secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a) = secantBaseMap W a := by
  change AdjoinRoot.lift _ _ (secantSum_relation W)
    (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = secantBaseMap W a
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

/-- The secant formula for the X generator of the actual coordinate ring. -/
theorem secantSumRingHom_X_formula :
    secantSumRingHom W (affineX W) =
      secantSlope W ^ 2 + secantBaseMap W W.a₁ * secantSlope W -
        secantBaseMap W W.a₂ - secantLeft W (affineX W) - secantRight W (affineX W) := by
  exact secantSumRingHom_X W

/-- The secant formula for the Y generator of the actual coordinate ring. -/
theorem secantSumRingHom_Y_formula :
    secantSumRingHom W (affineY W) =
      -(secantSlope W * (secantSumX W - secantLeft W (affineX W)) +
          secantLeft W (affineY W)) -
        secantBaseMap W W.a₁ * secantSumX W - secantBaseMap W W.a₃ := by
  exact secantSumRingHom_Y W

/-- The existing affine coordinate ring embeds by the actual standard Z chart. -/
def affineChartInclusion :
    Spec (CommRingCat.of (AffineCoordinateRing W)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (chartToAffine W)) ≫ zChartInclusion W

instance affineChartInclusion_isOpenImmersion : IsOpenImmersion (affineChartInclusion W) := by
  haveI : IsIso (Spec.map (CommRingCat.ofHom (chartToAffine W))) := by
    change IsIso (Scheme.Spec.mapIso (zChartRingEquiv W).toCommRingCatIso.op).hom
    infer_instance
  haveI : IsOpenImmersion (zChartInclusion W) := by
    dsimp only [zChartInclusion]
    infer_instance
  dsimp only [affineChartInclusion]
  infer_instance

@[reassoc] theorem affineChartInclusion_over :
    affineChartInclusion W ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))) := by
  simp only [affineChartInclusion, Category.assoc, zChartInclusion_over]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact chartToAffine_base W

private def affinePairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance affinePairInclusion_isOpenImmersion :
    IsOpenImmersion (affinePairInclusion W) := by
  dsimp only [affinePairInclusion]
  infer_instance

/-- The actual secant open subscheme. -/
def secantScheme : Scheme := Spec (CommRingCat.of (SecantRing W))

/-- The actual secant open immersion into the projective cubic's relative square. -/
def secantOpenInclusion :
    secantScheme W ⟶ pullback (structureMorphism W) (structureMorphism W) :=
  Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W))) ≫
    (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
      affinePairInclusion W

instance secantOpenInclusion_isOpenImmersion : IsOpenImmersion (secantOpenInclusion W) := by
  dsimp only [secantOpenInclusion]
  infer_instance

/-- The first projection of the secant open is the first universal affine point. -/
@[reassoc] theorem secantOpenInclusion_fst :
    secantOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (secantLeft W)) ≫ affineChartInclusion W := by
  simp only [secantOpenInclusion, affinePairInclusion, pullback.map, Category.assoc,
    pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- The second projection of the secant open is the second universal affine point. -/
@[reassoc] theorem secantOpenInclusion_snd :
    secantOpenInclusion W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom (secantRight W)) ≫ affineChartInclusion W := by
  simp only [secantOpenInclusion, affinePairInclusion, pullback.map, Category.assoc,
    pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem secantOpenInclusion_over :
    secantOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W = Spec.map (CommRingCat.ofHom (secantBaseMap W)) := by
  rw [← Category.assoc, secantOpenInclusion_fst, Category.assoc,
    affineChartInclusion_over, ← Spec.map_comp]
  rfl

/-- The secant addition morphism to the actual projective cubic, through its actual Z chart. -/
def secantSum : secantScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (secantSumRingHom W)) ≫ affineChartInclusion W

/-- The affine chart factorization of the actual secant morphism. -/
theorem secantSum_through_chart :
    secantSum W = Spec.map (CommRingCat.ofHom (secantSumRingHom W)) ≫
      Spec.map (CommRingCat.ofHom (chartToAffine W)) ≫ zChartInclusion W := rfl

/-- The constructed secant morphism is over the original coefficient scheme. -/
@[reassoc] theorem secantSum_over :
    secantSum W ≫ structureMorphism W =
      secantOpenInclusion W ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W := by
  rw [secantOpenInclusion_over]
  simp only [secantSum, Category.assoc, affineChartInclusion_over]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact secantSumRingHom_base W

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.SecantPairRing
#print axioms VasiuICM.WeierstrassCubic.secantDifference
#print axioms VasiuICM.WeierstrassCubic.SecantRing
#print axioms VasiuICM.WeierstrassCubic.secantBaseMap
#print axioms VasiuICM.WeierstrassCubic.secantLeft
#print axioms VasiuICM.WeierstrassCubic.secantRight
#print axioms VasiuICM.WeierstrassCubic.secantLeft_base
#print axioms VasiuICM.WeierstrassCubic.secantRight_base
#print axioms VasiuICM.WeierstrassCubic.secantInverse
#print axioms VasiuICM.WeierstrassCubic.secantInverse_mul_difference
#print axioms VasiuICM.WeierstrassCubic.secantSlope
#print axioms VasiuICM.WeierstrassCubic.secantSumX
#print axioms VasiuICM.WeierstrassCubic.secantSumY
#print axioms VasiuICM.WeierstrassCubic.secantSum_equation
#print axioms VasiuICM.WeierstrassCubic.secantSumRingHom
#print axioms VasiuICM.WeierstrassCubic.secantSumRingHom_X
#print axioms VasiuICM.WeierstrassCubic.secantSumRingHom_Y
#print axioms VasiuICM.WeierstrassCubic.secantSumRingHom_base
#print axioms VasiuICM.WeierstrassCubic.secantSumRingHom_X_formula
#print axioms VasiuICM.WeierstrassCubic.secantSumRingHom_Y_formula
#print axioms VasiuICM.WeierstrassCubic.affineChartInclusion
#print axioms VasiuICM.WeierstrassCubic.affineChartInclusion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.affineChartInclusion_over
#print axioms VasiuICM.WeierstrassCubic.secantScheme
#print axioms VasiuICM.WeierstrassCubic.secantOpenInclusion
#print axioms VasiuICM.WeierstrassCubic.secantOpenInclusion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.secantOpenInclusion_fst
#print axioms VasiuICM.WeierstrassCubic.secantOpenInclusion_snd
#print axioms VasiuICM.WeierstrassCubic.secantOpenInclusion_over
#print axioms VasiuICM.WeierstrassCubic.secantSum
#print axioms VasiuICM.WeierstrassCubic.secantSum_through_chart
#print axioms VasiuICM.WeierstrassCubic.secantSum_over
#print axioms VasiuICM.WeierstrassCubic.affineChartInclusion_over_assoc
#print axioms VasiuICM.WeierstrassCubic.secantOpenInclusion_fst_assoc
#print axioms VasiuICM.WeierstrassCubic.secantOpenInclusion_snd_assoc
#print axioms VasiuICM.WeierstrassCubic.secantOpenInclusion_over_assoc
#print axioms VasiuICM.WeierstrassCubic.secantSum_over_assoc
