import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapChart
import RequestProject.Vasiu.WeierstrassCubicBothInfinityReversedOverlapAlgebra

/-! # The actual first-affine overlap with reversed mixed inputs

The domain is the further localization at the original first input's Z/Y.
The map to Y×Z reverses the two actual inputs. Its line data keep the original
slope, intercept, and output triple, and exchange only the two input roots.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem bothInfinityFirstLineData_map {K : Type*} [CommRing K]
    (f : BothInfinityDRing W →+* K) :
    BothInfinityOverlapAlgebra.LineData (W.map (f.comp (bothInfinityDBase W)))
      (f (bothInfinityDInput W 2)) (f (bothInfinityDInput W 3))
      (f (bothInfinityDInput W 0)) (f (bothInfinityDInput W 1))
      (f (bothInfinityLineSlope W)) (f (bothInfinityLineIntercept W))
      (f (bothInfinityCoordinates W 0)) (f (bothInfinityCoordinates W 2)) :=
  BothInfinityOverlapAlgebra.LineData.swap (R := K) _ _ _ _ _ _ _ _ _
    (bothInfinityLineData_map W (K := K) f)

/-- The actual first-input Z/Y on the new neighborhood. -/
def bothInfinityFirstZ : BothInfinityRing W :=
  algebraMap (BothInfinityDRing W) (BothInfinityRing W) (bothInfinityDInput W 1)

abbrev BothInfinityFirstAffineRing := Localization.Away (bothInfinityFirstZ W)

-- Mathlib v4.34: public, so later files elaborate through the same instance (was private).
instance bothInfinityFirstAffineRing_commRing : CommRing (BothInfinityFirstAffineRing W) :=
  inferInstanceAs (CommRing (Localization.Away (bothInfinityFirstZ W)))

-- Dec 2 Mathlib: without this, `Localization.Away` over this ring takes its `CommMonoid` from
-- `OreLocalization.instCommMonoid` at every nesting level, and the kernel's instance check grows
-- exponentially with the depth; this keeps the next level's monoid one projection from `CommRing`.
instance (priority := high) bothInfinityFirstAffineRing_commMonoid : CommMonoid (BothInfinityFirstAffineRing W) :=
  @CommRing.toCommMonoid _ (bothInfinityFirstAffineRing_commRing W)
instance (priority := high) bothInfinityFirstAffineRing_ring : Ring (BothInfinityFirstAffineRing W) :=
  @CommRing.toRing _ (bothInfinityFirstAffineRing_commRing W)
instance (priority := high) bothInfinityFirstAffineRing_commSemiring : CommSemiring (BothInfinityFirstAffineRing W) :=
  @CommRing.toCommSemiring _ (bothInfinityFirstAffineRing_commRing W)
instance (priority := high) bothInfinityFirstAffineRing_semiring : Semiring (BothInfinityFirstAffineRing W) :=
  @CommSemiring.toSemiring _ (bothInfinityFirstAffineRing_commSemiring W)

def bothInfinityFirstAffineMap : BothInfinityRing W →+* BothInfinityFirstAffineRing W :=
  algebraMap _ _

def bothInfinityFirstAffineFromD : BothInfinityDRing W →+* BothInfinityFirstAffineRing W :=
  (bothInfinityFirstAffineMap W).comp (algebraMap (BothInfinityDRing W) (BothInfinityRing W))

def bothInfinityFirstAffineFromPair : BothInfinityPairRing W →+* BothInfinityFirstAffineRing W :=
  (bothInfinityFirstAffineMap W).comp (bothInfinityToRing W)

def bothInfinityFirstAffineBase : A →+* BothInfinityFirstAffineRing W :=
  (bothInfinityFirstAffineFromD W).comp (bothInfinityDBase W)

-- Mathlib v4.34: public, so later files elaborate through the same instance (was private).
instance bothInfinityFirstAffineRing_algebra : Algebra A (BothInfinityFirstAffineRing W) :=
  (bothInfinityFirstAffineBase W).toAlgebra

instance (priority := 2000) bothInfinityFirstAffineRing_smul :
    SMul A (BothInfinityFirstAffineRing W) :=
  (bothInfinityFirstAffineRing_algebra W).toSMul

instance (priority := 2000) bothInfinityFirstAffineRing_module : Module A (BothInfinityFirstAffineRing W) :=
  @Algebra.toModule A (BothInfinityFirstAffineRing W)
    (inferInstance : CommSemiring A) (inferInstance : Semiring (BothInfinityFirstAffineRing W))
    (bothInfinityFirstAffineRing_algebra W)

-- Mathlib v4.34: public, so later files elaborate through the same instance (was private).
instance bothInfinityFirstAffineRing_selfTower :
    IsScalarTower A A (BothInfinityFirstAffineRing W) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := A)
    (A := BothInfinityFirstAffineRing W) (fun _ => rfl)

@[simp] theorem bothInfinityFirstAffineFromPair_base (a : A) :
    bothInfinityFirstAffineFromPair W (algebraMap A (BothInfinityPairRing W) a) =
      bothInfinityFirstAffineBase W a := rfl

def bothInfinityFirstInputIndex : Fin 4 → Fin 4 := ![2,3,0,1]

def bothInfinityFirstAffineInput (i : Fin 4) : BothInfinityFirstAffineRing W :=
  bothInfinityFirstAffineFromD W (bothInfinityDInput W (bothInfinityFirstInputIndex i))

def bothInfinityFirstAffineLeft : YAffineRing W →+* BothInfinityFirstAffineRing W :=
  (bothInfinityFirstAffineFromPair W).comp (bothInfinityPairRight W)

def bothInfinityFirstAffineRight : YAffineRing W →+* BothInfinityFirstAffineRing W :=
  (bothInfinityFirstAffineFromPair W).comp (bothInfinityPairLeft W)

@[simp] theorem bothInfinityFirstAffineLeft_base (a : A) :
    bothInfinityFirstAffineLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      bothInfinityFirstAffineBase W a := by
  simp only [bothInfinityFirstAffineLeft, RingHom.comp_apply, bothInfinityPairRight_base,
    bothInfinityFirstAffineFromPair_base]

@[simp] theorem bothInfinityFirstAffineRight_base (a : A) :
    bothInfinityFirstAffineRight W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      bothInfinityFirstAffineBase W a := by
  simp only [bothInfinityFirstAffineRight, RingHom.comp_apply, bothInfinityPairLeft_base,
    bothInfinityFirstAffineFromPair_base]

def bothInfinityFirstAffineInvT : BothInfinityFirstAffineRing W :=
  IsLocalization.Away.invSelf (S := BothInfinityFirstAffineRing W) (bothInfinityFirstZ W)

theorem bothInfinityFirstAffineInvT_spec :
    bothInfinityFirstAffineInput W 3*bothInfinityFirstAffineInvT W = 1 :=
  IsLocalization.Away.mul_invSelf (S := BothInfinityFirstAffineRing W) (bothInfinityFirstZ W)

theorem bothInfinityFirstAffineRight_equation :
    (W.map (bothInfinityFirstAffineBase W)).toProjective.Equation
      ![bothInfinityFirstAffineInput W 2,1,bothInfinityFirstAffineInput W 3] := by
  have h := yCoordinateRing_equation_map W (K := BothInfinityFirstAffineRing W)
    (bothInfinityFirstAffineRight W)
  have hb : (bothInfinityFirstAffineRight W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) =
      bothInfinityFirstAffineBase W := RingHom.ext (bothInfinityFirstAffineRight_base W)
  rw [hb] at h
  exact h

private theorem bothInfinityFirstAffineSecond_relation :
    W.toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (bothInfinityFirstAffineBase W)
        (bothInfinityFirstAffineInput W 2*bothInfinityFirstAffineInvT W))
      (bothInfinityFirstAffineInvT W) = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply, ← WeierstrassCurve.Affine.map_polynomial]
  exact InputInfinityAlgebra.affine_of_yChart _ _ _ _
    (bothInfinityFirstAffineRight_equation W) (bothInfinityFirstAffineInvT_spec W)

/-- Actual quotient descent for the normalized original first input. -/
def bothInfinityFirstAffineSecond : AffineCoordinateRing W →+* BothInfinityFirstAffineRing W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (bothInfinityFirstAffineBase W)
      (bothInfinityFirstAffineInput W 2*bothInfinityFirstAffineInvT W))
    (bothInfinityFirstAffineInvT W) (bothInfinityFirstAffineSecond_relation W)

@[simp] theorem bothInfinityFirstAffineSecond_X :
    bothInfinityFirstAffineSecond W (affineX W) =
      bothInfinityFirstAffineInput W 2*bothInfinityFirstAffineInvT W := by
  change AdjoinRoot.lift _ _ (bothInfinityFirstAffineSecond_relation W)
    (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem bothInfinityFirstAffineSecond_Y :
    bothInfinityFirstAffineSecond W (affineY W) = bothInfinityFirstAffineInvT W := by
  change AdjoinRoot.lift _ _ (bothInfinityFirstAffineSecond_relation W)
    (AdjoinRoot.root W.toAffine.polynomial) = _
  exact AdjoinRoot.lift_root _

@[simp] theorem bothInfinityFirstAffineSecond_base (a : A) :
    bothInfinityFirstAffineSecond W (algebraMap A (AffineCoordinateRing W) a) =
      bothInfinityFirstAffineBase W a := by
  change AdjoinRoot.lift _ _ (bothInfinityFirstAffineSecond_relation W)
    (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private def bothInfinityFirstAffineLeftAlg : YAffineRing W →ₐ[A] BothInfinityFirstAffineRing W where
  __ := bothInfinityFirstAffineLeft W
  commutes' := bothInfinityFirstAffineLeft_base W

private def bothInfinityFirstAffineSecondAlg :
    AffineCoordinateRing W →ₐ[A] BothInfinityFirstAffineRing W where
  __ := bothInfinityFirstAffineSecond W
  commutes' := bothInfinityFirstAffineSecond_base W

/-- The actual reversed mixed-input tensor map on D(v) in the new neighborhood. -/
def bothInfinityFirstAffineToMixed : InputInfinityPairRing W →+* BothInfinityFirstAffineRing W :=
  (Algebra.TensorProduct.lift (bothInfinityFirstAffineLeftAlg W)
    (bothInfinityFirstAffineSecondAlg W) (fun _ _ => mul_comm _ _)).toRingHom

@[simp] theorem bothInfinityFirstAffineToMixed_left (r : YAffineRing W) :
    bothInfinityFirstAffineToMixed W (inputInfinityPairLeft W r) =
      bothInfinityFirstAffineLeft W r := by
  change Algebra.TensorProduct.lift (bothInfinityFirstAffineLeftAlg W)
    (bothInfinityFirstAffineSecondAlg W) (fun _ _ => mul_comm _ _) (r ⊗ₜ[A] 1) = _
  simp only [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
  rfl

@[simp] theorem bothInfinityFirstAffineToMixed_right (r : AffineCoordinateRing W) :
    bothInfinityFirstAffineToMixed W (inputInfinityPairRight W r) =
      bothInfinityFirstAffineSecond W r := by
  change Algebra.TensorProduct.lift (bothInfinityFirstAffineLeftAlg W)
    (bothInfinityFirstAffineSecondAlg W) (fun _ _ => mul_comm _ _) (1 ⊗ₜ[A] r) = _
  simp only [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  rfl

@[simp] theorem bothInfinityFirstAffineToMixed_base (a : A) :
    bothInfinityFirstAffineToMixed W (algebraMap A (InputInfinityPairRing W) a) =
      bothInfinityFirstAffineBase W a := by
  change bothInfinityFirstAffineToMixed W
    (inputInfinityPairLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = _
  rw [bothInfinityFirstAffineToMixed_left, bothInfinityFirstAffineLeft_base]

def bothInfinityFirstAffineCoordinates (i : Fin 3) : BothInfinityFirstAffineRing W :=
  bothInfinityFirstAffineFromD W (bothInfinityCoordinates W i)

def bothInfinityFirstAffineYInv : BothInfinityFirstAffineRing W :=
  bothInfinityFirstAffineMap W
    (IsLocalization.Away.invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1))

theorem bothInfinityFirstAffineYInv_spec :
    bothInfinityFirstAffineCoordinates W 1*bothInfinityFirstAffineYInv W = 1 := by
  have h := congrArg (bothInfinityFirstAffineMap W)
    (IsLocalization.Away.mul_invSelf (S := BothInfinityRing W) (bothInfinityCoordinates W 1))
  simpa only [RingHom.map_mul, RingHom.map_one] using! h

def bothInfinityFirstAffineOutput : YAffineRing W →+* BothInfinityFirstAffineRing W :=
  (bothInfinityFirstAffineMap W).comp (bothInfinitySumRingHom W)

@[simp] theorem bothInfinityFirstAffineOutput_base (a : A) :
    bothInfinityFirstAffineOutput W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      bothInfinityFirstAffineBase W a := by
  simp only [bothInfinityFirstAffineOutput, RingHom.comp_apply, bothInfinitySumRingHom_base]
  rfl

@[simp] theorem bothInfinityFirstAffineOutput_U :
    bothInfinityFirstAffineOutput W (affineU W) =
      bothInfinityFirstAffineCoordinates W 0*bothInfinityFirstAffineYInv W := by
  simp only [bothInfinityFirstAffineOutput, RingHom.comp_apply, bothInfinitySumRingHom_U]
  exact RingHom.map_mul (bothInfinityFirstAffineMap W) _ _

@[simp] theorem bothInfinityFirstAffineOutput_V :
    bothInfinityFirstAffineOutput W (affineV W) =
      bothInfinityFirstAffineCoordinates W 2*bothInfinityFirstAffineYInv W := by
  simp only [bothInfinityFirstAffineOutput, RingHom.comp_apply, bothInfinitySumRingHom_V]
  exact RingHom.map_mul (bothInfinityFirstAffineMap W) _ _

def bothInfinityFirstAffineScheme : Scheme := Spec (CommRingCat.of (BothInfinityFirstAffineRing W))

def bothInfinityFirstAffineInclusion : bothInfinityFirstAffineScheme W ⟶ bothInfinityScheme W :=
  Spec.map (CommRingCat.ofHom (bothInfinityFirstAffineMap W))

instance bothInfinityFirstAffineInclusion_isOpenImmersion :
    IsOpenImmersion (bothInfinityFirstAffineInclusion W) := by
  dsimp only [bothInfinityFirstAffineInclusion,bothInfinityFirstAffineMap]
  infer_instance

def bothInfinityFirstAffineToMixedScheme : bothInfinityFirstAffineScheme W ⟶
    Spec (CommRingCat.of (InputInfinityPairRing W)) :=
  Spec.map (CommRingCat.ofHom (bothInfinityFirstAffineToMixed W))

end VasiuICM.WeierstrassCubic
