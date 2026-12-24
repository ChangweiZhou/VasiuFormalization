import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapAlgebra
import RequestProject.Vasiu.WeierstrassCubicBothInfinityCoverage
import RequestProject.Vasiu.WeierstrassCubicInputInfinityAttachment

/-! # Actual coordinates on the second-affine overlap of the (O,O) chart

The source is the actual further localization of BothInfinityRing at the
second input's Z/Y coordinate. Its map to the actual Y×Z tensor ring is built
from the genuine first Y input and the quotient-descended normalized second
input. All line identities are transported from the checked generic proof.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate

namespace BothInfinityOverlapAlgebra
variable {B C : Type*} [CommRing B] [CommRing C]

theorem LineData.map (W : WeierstrassCurve B) (u v s t l m r z : B)
    (h : LineData W u v s t l m r z) (f : B →+* C) :
    LineData (W.map f) (f u) (f v) (f s) (f t) (f l) (f m) (f r) (f z) where
  first := by simpa only [map_add,map_mul] using! congrArg f h.first
  second := by simpa only [map_add,map_mul] using! congrArg f h.second
  third := by simpa only [map_add,map_mul] using! congrArg f h.third
  quadratic := by
    simpa [BothInfinityAlgebra.quadraticCoefficient, BothInfinityAlgebra.leadingDenominator,
      WeierstrassCurve.map, map_ofNat] using congrArg f h.quadratic
  linear := by
    simpa [BothInfinityAlgebra.linearCoefficient, BothInfinityAlgebra.leadingDenominator,
      WeierstrassCurve.map, map_ofNat] using congrArg f h.linear
  constant := by
    simpa [BothInfinityAlgebra.constantCoefficient, BothInfinityAlgebra.leadingDenominator,
      WeierstrassCurve.map, map_ofNat] using congrArg f h.constant

end BothInfinityOverlapAlgebra

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Public transportable inverse equation for the first actual localization. -/
theorem bothInfinityD_A_inverse :
    BothInfinityAlgebra.differenceDenominator (W.map (bothInfinityDBase W))
        (bothInfinityDInput W 0) (bothInfinityDInput W 1) (bothInfinityDInput W 3) *
      bothInfinityDAInv W = 1 := by
  have h := congrArg (algebraMap (BothInfinityARing W) (BothInfinityDRing W))
    (IsLocalization.Away.mul_invSelf (S := BothInfinityARing W) (bothInfinityA W))
  simpa only [bothInfinityA, bothInfinityDInput, bothInfinityAInput, bothInfinityDAInv,
    bothInfinityDBase, bothInfinityABase, bothInfinityAInv,
    BothInfinityAlgebra.differenceDenominator, WeierstrassCurve.map, RingHom.comp_apply,
    RingHom.map_add, RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, RingHom.map_one] using h

/-- Public transportable inverse equation for the second actual localization. -/
theorem bothInfinityD_D_inverse :
    BothInfinityAlgebra.leadingDenominator (W.map (bothInfinityDBase W))
        (BothInfinityAlgebra.differenceNumerator (W.map (bothInfinityDBase W))
          (bothInfinityDInput W 0) (bothInfinityDInput W 2) (bothInfinityDInput W 3) *
            bothInfinityDAInv W) * bothInfinityDInv W = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := BothInfinityDRing W) (bothInfinityD W)
  simpa only [bothInfinityD, bothInfinitySlope, bothInfinityDInput, bothInfinityDAInv,
    bothInfinityDBase, bothInfinityDInv, BothInfinityAlgebra.leadingDenominator,
    BothInfinityAlgebra.differenceNumerator, WeierstrassCurve.map, RingHom.comp_apply,
    RingHom.map_add, RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, RingHom.map_one] using h

def bothInfinityDInputLeft : YAffineRing W →+* BothInfinityDRing W :=
  ((algebraMap (BothInfinityARing W) (BothInfinityDRing W)).comp
    (algebraMap (BothInfinityPairRing W) (BothInfinityARing W))).comp (bothInfinityPairLeft W)

def bothInfinityDInputRight : YAffineRing W →+* BothInfinityDRing W :=
  ((algebraMap (BothInfinityARing W) (BothInfinityDRing W)).comp
    (algebraMap (BothInfinityPairRing W) (BothInfinityARing W))).comp (bothInfinityPairRight W)

@[simp] theorem bothInfinityDInputLeft_base (a : A) :
    bothInfinityDInputLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = bothInfinityDBase W a := by
  simp only [bothInfinityDInputLeft, RingHom.comp_apply, bothInfinityPairLeft_base]
  rfl

@[simp] theorem bothInfinityDInputRight_base (a : A) :
    bothInfinityDInputRight W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = bothInfinityDBase W a := by
  simp only [bothInfinityDInputRight, RingHom.comp_apply, bothInfinityPairRight_base]
  rfl

private theorem bothInfinityDInputLeft_equation :
    (W.map (bothInfinityDBase W)).toProjective.Equation
      ![bothInfinityDInput W 0,1,bothInfinityDInput W 1] := by
  have h := yCoordinateRing_equation_map W (K := BothInfinityDRing W) (bothInfinityDInputLeft W)
  have hb : (bothInfinityDInputLeft W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) = bothInfinityDBase W :=
    RingHom.ext (bothInfinityDInputLeft_base W)
  rw [hb] at h
  exact h

private theorem bothInfinityDInputRight_equation :
    (W.map (bothInfinityDBase W)).toProjective.Equation
      ![bothInfinityDInput W 2,1,bothInfinityDInput W 3] := by
  have h := yCoordinateRing_equation_map W (K := BothInfinityDRing W) (bothInfinityDInputRight W)
  have hb : (bothInfinityDInputRight W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) = bothInfinityDBase W :=
    RingHom.ext (bothInfinityDInputRight_base W)
  rw [hb] at h
  exact h

def bothInfinityLineSlope : BothInfinityDRing W :=
  BothInfinityAlgebra.differenceNumerator (W.map (bothInfinityDBase W))
    (bothInfinityDInput W 0) (bothInfinityDInput W 2) (bothInfinityDInput W 3)*
      bothInfinityDAInv W

def bothInfinityLineIntercept : BothInfinityDRing W :=
  bothInfinityDInput W 3-bothInfinityLineSlope W*bothInfinityDInput W 2

theorem bothInfinityLineData :
    BothInfinityOverlapAlgebra.LineData (W.map (bothInfinityDBase W))
      (bothInfinityDInput W 0) (bothInfinityDInput W 1)
      (bothInfinityDInput W 2) (bothInfinityDInput W 3)
      (bothInfinityLineSlope W) (bothInfinityLineIntercept W)
      (bothInfinityCoordinates W 0) (bothInfinityCoordinates W 2) :=
  BothInfinityOverlapAlgebra.canonicalLineData _ _ _ _ _ _ _
    (bothInfinityDInputLeft_equation W) (bothInfinityDInputRight_equation W)
    (bothInfinityD_A_inverse W) (bothInfinityD_D_inverse W)

theorem bothInfinityLineData_map {K : Type*} [CommRing K]
    (f : BothInfinityDRing W →+* K) :
    BothInfinityOverlapAlgebra.LineData (W.map (f.comp (bothInfinityDBase W)))
      (f (bothInfinityDInput W 0)) (f (bothInfinityDInput W 1))
      (f (bothInfinityDInput W 2)) (f (bothInfinityDInput W 3))
      (f (bothInfinityLineSlope W)) (f (bothInfinityLineIntercept W))
      (f (bothInfinityCoordinates W 0)) (f (bothInfinityCoordinates W 2)) := by
  simpa only [WeierstrassCurve.map_map] using!
    BothInfinityOverlapAlgebra.LineData.map (C := K) _ _ _ _ _ _ _ _ _ (bothInfinityLineData W) f

theorem bothInfinityCoordinates_map_form {K : Type*} [CommRing K]
    (f : BothInfinityDRing W →+* K) :
    (fun i => f (bothInfinityCoordinates W i)) =
      ![f (bothInfinityCoordinates W 0),
        -1-(f.comp (bothInfinityDBase W)) W.a₁*f (bothInfinityCoordinates W 0)-
          (f.comp (bothInfinityDBase W)) W.a₃*f (bothInfinityCoordinates W 2),
        f (bothInfinityCoordinates W 2)] := by
  ext i
  fin_cases i
  · rfl
  · change f (-1-(bothInfinityDBase W) W.a₁*bothInfinityCoordinates W 0-
        (bothInfinityDBase W) W.a₃*bothInfinityCoordinates W 2) = _
    simp only [RingHom.map_sub, RingHom.map_neg, RingHom.map_one, RingHom.map_mul,
      RingHom.comp_apply]
    rfl
  · rfl

/-- The actual second-input Z/Y on the new neighborhood. -/
def bothInfinitySecondZ : BothInfinityRing W :=
  algebraMap (BothInfinityDRing W) (BothInfinityRing W) (bothInfinityDInput W 3)

abbrev BothInfinitySecondAffineRing := Localization.Away (bothInfinitySecondZ W)

-- Dec 2 Mathlib: public, so the agreement file can build its rings over the same instance (was private).
instance bothInfinitySecondAffineRing_commRing : CommRing (BothInfinitySecondAffineRing W) :=
  inferInstanceAs (CommRing (Localization.Away (bothInfinitySecondZ W)))

-- Dec 2 Mathlib: without this, `Localization.Away` over this ring takes its `CommMonoid` from
-- `OreLocalization.instCommMonoid` at every nesting level, and the kernel's instance check grows
-- exponentially with the depth; this keeps the next level's monoid one projection from `CommRing`.
instance (priority := high) bothInfinitySecondAffineRing_commMonoid : CommMonoid (BothInfinitySecondAffineRing W) :=
  @CommRing.toCommMonoid _ (bothInfinitySecondAffineRing_commRing W)
instance (priority := high) bothInfinitySecondAffineRing_ring : Ring (BothInfinitySecondAffineRing W) :=
  @CommRing.toRing _ (bothInfinitySecondAffineRing_commRing W)
instance (priority := high) bothInfinitySecondAffineRing_commSemiring : CommSemiring (BothInfinitySecondAffineRing W) :=
  @CommRing.toCommSemiring _ (bothInfinitySecondAffineRing_commRing W)
instance (priority := high) bothInfinitySecondAffineRing_semiring : Semiring (BothInfinitySecondAffineRing W) :=
  @CommSemiring.toSemiring _ (bothInfinitySecondAffineRing_commSemiring W)

def bothInfinitySecondAffineMap : BothInfinityRing W →+* BothInfinitySecondAffineRing W :=
  algebraMap _ _

def bothInfinitySecondAffineFromD : BothInfinityDRing W →+* BothInfinitySecondAffineRing W :=
  (bothInfinitySecondAffineMap W).comp (algebraMap (BothInfinityDRing W) (BothInfinityRing W))

def bothInfinitySecondAffineFromPair : BothInfinityPairRing W →+* BothInfinitySecondAffineRing W :=
  (bothInfinitySecondAffineMap W).comp (bothInfinityToRing W)

def bothInfinitySecondAffineBase : A →+* BothInfinitySecondAffineRing W :=
  (bothInfinitySecondAffineFromD W).comp (bothInfinityDBase W)

private instance bothInfinitySecondAffineRing_algebra : Algebra A (BothInfinitySecondAffineRing W) :=
  (bothInfinitySecondAffineBase W).toAlgebra

private instance (priority := 2000) bothInfinitySecondAffineRing_smul :
    SMul A (BothInfinitySecondAffineRing W) :=
  (bothInfinitySecondAffineRing_algebra W).toSMul

private instance (priority := 2000) bothInfinitySecondAffineRing_module : Module A (BothInfinitySecondAffineRing W) :=
  @Algebra.toModule A (BothInfinitySecondAffineRing W)
    (inferInstance : CommSemiring A) (inferInstance : Semiring (BothInfinitySecondAffineRing W))
    (bothInfinitySecondAffineRing_algebra W)

private instance bothInfinitySecondAffineRing_selfTower :
    IsScalarTower A A (BothInfinitySecondAffineRing W) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := A)
    (A := BothInfinitySecondAffineRing W) (fun _ => rfl)

@[simp] theorem bothInfinitySecondAffineFromPair_base (a : A) :
    bothInfinitySecondAffineFromPair W (algebraMap A (BothInfinityPairRing W) a) =
      bothInfinitySecondAffineBase W a := rfl

def bothInfinitySecondAffineInput (i : Fin 4) : BothInfinitySecondAffineRing W :=
  bothInfinitySecondAffineFromD W (bothInfinityDInput W i)

def bothInfinitySecondAffineLeft : YAffineRing W →+* BothInfinitySecondAffineRing W :=
  (bothInfinitySecondAffineFromPair W).comp (bothInfinityPairLeft W)

def bothInfinitySecondAffineRight : YAffineRing W →+* BothInfinitySecondAffineRing W :=
  (bothInfinitySecondAffineFromPair W).comp (bothInfinityPairRight W)

@[simp] theorem bothInfinitySecondAffineLeft_base (a : A) :
    bothInfinitySecondAffineLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      bothInfinitySecondAffineBase W a := by
  simp only [bothInfinitySecondAffineLeft, RingHom.comp_apply, bothInfinityPairLeft_base,
    bothInfinitySecondAffineFromPair_base]

@[simp] theorem bothInfinitySecondAffineRight_base (a : A) :
    bothInfinitySecondAffineRight W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      bothInfinitySecondAffineBase W a := by
  simp only [bothInfinitySecondAffineRight, RingHom.comp_apply, bothInfinityPairRight_base,
    bothInfinitySecondAffineFromPair_base]

def bothInfinitySecondAffineInvT : BothInfinitySecondAffineRing W :=
  IsLocalization.Away.invSelf (S := BothInfinitySecondAffineRing W) (bothInfinitySecondZ W)

theorem bothInfinitySecondAffineInvT_spec :
    bothInfinitySecondAffineInput W 3*bothInfinitySecondAffineInvT W = 1 :=
  IsLocalization.Away.mul_invSelf (S := BothInfinitySecondAffineRing W) (bothInfinitySecondZ W)

theorem bothInfinitySecondAffineRight_equation :
    (W.map (bothInfinitySecondAffineBase W)).toProjective.Equation
      ![bothInfinitySecondAffineInput W 2,1,bothInfinitySecondAffineInput W 3] := by
  have h := yCoordinateRing_equation_map W (K := BothInfinitySecondAffineRing W)
    (bothInfinitySecondAffineRight W)
  have hb : (bothInfinitySecondAffineRight W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) =
      bothInfinitySecondAffineBase W := RingHom.ext (bothInfinitySecondAffineRight_base W)
  rw [hb] at h
  exact h

private theorem bothInfinitySecondAffineSecond_relation :
    W.toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (bothInfinitySecondAffineBase W)
        (bothInfinitySecondAffineInput W 2*bothInfinitySecondAffineInvT W))
      (bothInfinitySecondAffineInvT W) = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply, ← WeierstrassCurve.Affine.map_polynomial]
  exact InputInfinityAlgebra.affine_of_yChart _ _ _ _
    (bothInfinitySecondAffineRight_equation W) (bothInfinitySecondAffineInvT_spec W)

/-- Actual quotient descent for the normalized second affine input. -/
def bothInfinitySecondAffineSecond : AffineCoordinateRing W →+* BothInfinitySecondAffineRing W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (bothInfinitySecondAffineBase W)
      (bothInfinitySecondAffineInput W 2*bothInfinitySecondAffineInvT W))
    (bothInfinitySecondAffineInvT W) (bothInfinitySecondAffineSecond_relation W)

@[simp] theorem bothInfinitySecondAffineSecond_X :
    bothInfinitySecondAffineSecond W (affineX W) =
      bothInfinitySecondAffineInput W 2*bothInfinitySecondAffineInvT W := by
  change AdjoinRoot.lift _ _ (bothInfinitySecondAffineSecond_relation W)
    (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem bothInfinitySecondAffineSecond_Y :
    bothInfinitySecondAffineSecond W (affineY W) = bothInfinitySecondAffineInvT W := by
  change AdjoinRoot.lift _ _ (bothInfinitySecondAffineSecond_relation W)
    (AdjoinRoot.root W.toAffine.polynomial) = _
  exact AdjoinRoot.lift_root _

@[simp] theorem bothInfinitySecondAffineSecond_base (a : A) :
    bothInfinitySecondAffineSecond W (algebraMap A (AffineCoordinateRing W) a) =
      bothInfinitySecondAffineBase W a := by
  change AdjoinRoot.lift _ _ (bothInfinitySecondAffineSecond_relation W)
    (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private def bothInfinitySecondAffineLeftAlg : YAffineRing W →ₐ[A] BothInfinitySecondAffineRing W where
  __ := bothInfinitySecondAffineLeft W
  commutes' := bothInfinitySecondAffineLeft_base W

private def bothInfinitySecondAffineSecondAlg :
    AffineCoordinateRing W →ₐ[A] BothInfinitySecondAffineRing W where
  __ := bothInfinitySecondAffineSecond W
  commutes' := bothInfinitySecondAffineSecond_base W

/-- The actual mixed-input tensor map on D(t) in the new neighborhood. -/
def bothInfinitySecondAffineToMixed : InputInfinityPairRing W →+* BothInfinitySecondAffineRing W :=
  (Algebra.TensorProduct.lift (bothInfinitySecondAffineLeftAlg W)
    (bothInfinitySecondAffineSecondAlg W) (fun _ _ => mul_comm _ _)).toRingHom

@[simp] theorem bothInfinitySecondAffineToMixed_left (r : YAffineRing W) :
    bothInfinitySecondAffineToMixed W (inputInfinityPairLeft W r) =
      bothInfinitySecondAffineLeft W r := by
  change Algebra.TensorProduct.lift (bothInfinitySecondAffineLeftAlg W)
    (bothInfinitySecondAffineSecondAlg W) (fun _ _ => mul_comm _ _) (r ⊗ₜ[A] 1) = _
  simp only [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
  rfl

@[simp] theorem bothInfinitySecondAffineToMixed_right (r : AffineCoordinateRing W) :
    bothInfinitySecondAffineToMixed W (inputInfinityPairRight W r) =
      bothInfinitySecondAffineSecond W r := by
  change Algebra.TensorProduct.lift (bothInfinitySecondAffineLeftAlg W)
    (bothInfinitySecondAffineSecondAlg W) (fun _ _ => mul_comm _ _) (1 ⊗ₜ[A] r) = _
  simp only [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  rfl

@[simp] theorem bothInfinitySecondAffineToMixed_base (a : A) :
    bothInfinitySecondAffineToMixed W (algebraMap A (InputInfinityPairRing W) a) =
      bothInfinitySecondAffineBase W a := by
  change bothInfinitySecondAffineToMixed W
    (inputInfinityPairLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = _
  rw [bothInfinitySecondAffineToMixed_left, bothInfinitySecondAffineLeft_base]

def bothInfinitySecondAffineCoordinates (i : Fin 3) : BothInfinitySecondAffineRing W :=
  bothInfinitySecondAffineFromD W (bothInfinityCoordinates W i)

def bothInfinitySecondAffineYInv : BothInfinitySecondAffineRing W :=
  bothInfinitySecondAffineMap W
    (IsLocalization.Away.invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1))

theorem bothInfinitySecondAffineYInv_spec :
    bothInfinitySecondAffineCoordinates W 1*bothInfinitySecondAffineYInv W = 1 := by
  have h := congrArg (bothInfinitySecondAffineMap W)
    (IsLocalization.Away.mul_invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1))
  simpa only [RingHom.map_mul, RingHom.map_one] using! h

def bothInfinitySecondAffineOutput : YAffineRing W →+* BothInfinitySecondAffineRing W :=
  (bothInfinitySecondAffineMap W).comp (bothInfinitySumRingHom W)

@[simp] theorem bothInfinitySecondAffineOutput_base (a : A) :
    bothInfinitySecondAffineOutput W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      bothInfinitySecondAffineBase W a := by
  simp only [bothInfinitySecondAffineOutput, RingHom.comp_apply, bothInfinitySumRingHom_base]
  rfl

@[simp] theorem bothInfinitySecondAffineOutput_U :
    bothInfinitySecondAffineOutput W (affineU W) =
      bothInfinitySecondAffineCoordinates W 0*bothInfinitySecondAffineYInv W := by
  simp only [bothInfinitySecondAffineOutput, RingHom.comp_apply, bothInfinitySumRingHom_U]
  exact RingHom.map_mul (bothInfinitySecondAffineMap W) _ _

@[simp] theorem bothInfinitySecondAffineOutput_V :
    bothInfinitySecondAffineOutput W (affineV W) =
      bothInfinitySecondAffineCoordinates W 2*bothInfinitySecondAffineYInv W := by
  simp only [bothInfinitySecondAffineOutput, RingHom.comp_apply, bothInfinitySumRingHom_V]
  exact RingHom.map_mul (bothInfinitySecondAffineMap W) _ _

def bothInfinitySecondAffineScheme : Scheme := Spec (CommRingCat.of (BothInfinitySecondAffineRing W))

def bothInfinitySecondAffineInclusion : bothInfinitySecondAffineScheme W ⟶ bothInfinityScheme W :=
  Spec.map (CommRingCat.ofHom (bothInfinitySecondAffineMap W))

instance bothInfinitySecondAffineInclusion_isOpenImmersion :
    IsOpenImmersion (bothInfinitySecondAffineInclusion W) := by
  dsimp only [bothInfinitySecondAffineInclusion,bothInfinitySecondAffineMap]
  infer_instance

def bothInfinitySecondAffineToMixedScheme : bothInfinitySecondAffineScheme W ⟶
    Spec (CommRingCat.of (InputInfinityPairRing W)) :=
  Spec.map (CommRingCat.ofHom (bothInfinitySecondAffineToMixed W))

end VasiuICM.WeierstrassCubic
