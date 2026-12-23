import RequestProject.Vasiu.WeierstrassCubicInputInfinityChart
import RequestProject.Vasiu.WeierstrassCubicInputInfinitySecantAlgebra
import RequestProject.Vasiu.WeierstrassCubicAffineAddition

/-! # The actual D(vE) overlap with the secant chart

The first input [u:1:v] becomes (u/v,1/v). Both v and E are inverted;
vE = d³ then supplies a concrete inverse of d. Every ring map below is
constructed from the original equations, not supplied as compatibility data.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate

section Localization
variable {B S : Type*} [CommRing B] [CommRing S]

private theorem infinityMappedInverse_spec (f : B →+* S) (a : B)
    (g : Localization.Away a →+* S)
    (hg : ∀ b, g (algebraMap B (Localization.Away a) b) = f b) :
    f a * g (IsLocalization.Away.invSelf (S := Localization.Away a) a) = 1 := by
  have h := congrArg g (IsLocalization.Away.mul_invSelf (S := Localization.Away a) a)
  simpa only [map_mul, map_one, hg] using! h

end Localization

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

abbrev InputInfinityOverlapRing := Localization.Away
  (inputInfinityPairLeft W (affineV W) * inputInfinityDenominator W)

def inputInfinityOverlapMap : InputInfinityPairRing W →+* InputInfinityOverlapRing W :=
  algebraMap _ _

def inputInfinityOverlapBase : A →+* InputInfinityOverlapRing W :=
  (inputInfinityOverlapMap W).comp (algebraMap A (InputInfinityPairRing W))

def inputInfinityOverlapLeft : YAffineRing W →+* InputInfinityOverlapRing W :=
  (inputInfinityOverlapMap W).comp (inputInfinityPairLeft W)

def inputInfinityOverlapRight : AffineCoordinateRing W →+* InputInfinityOverlapRing W :=
  (inputInfinityOverlapMap W).comp (inputInfinityPairRight W)

@[simp] theorem inputInfinityOverlapLeft_base (a : A) :
    inputInfinityOverlapLeft W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      inputInfinityOverlapBase W a := by
  simp only [inputInfinityOverlapLeft, inputInfinityOverlapBase,
    RingHom.comp_apply, inputInfinityPairLeft_base]

@[simp] theorem inputInfinityOverlapRight_base (a : A) :
    inputInfinityOverlapRight W (algebraMap A (AffineCoordinateRing W) a) =
      inputInfinityOverlapBase W a := by
  simp only [inputInfinityOverlapRight, inputInfinityOverlapBase,
    RingHom.comp_apply, inputInfinityPairRight_base]

def inputInfinityOverlapU := inputInfinityOverlapLeft W (affineU W)
def inputInfinityOverlapV := inputInfinityOverlapLeft W (affineV W)
def inputInfinityOverlapX := inputInfinityOverlapRight W (affineX W)
def inputInfinityOverlapY := inputInfinityOverlapRight W (affineY W)
def inputInfinityOverlapE := inputInfinityOverlapMap W (inputInfinityDenominator W)

def inputInfinityOverlapFromV :
    Localization.Away (inputInfinityPairLeft W (affineV W)) →+* InputInfinityOverlapRing W :=
  IsLocalization.Away.awayToAwayRight
    (inputInfinityPairLeft W (affineV W)) (inputInfinityDenominator W)

def inputInfinityOverlapFromNew : InputInfinityRing W →+* InputInfinityOverlapRing W :=
  IsLocalization.Away.awayToAwayLeft
    (inputInfinityDenominator W) (inputInfinityPairLeft W (affineV W))

@[simp] theorem inputInfinityOverlapFromV_pair (r : InputInfinityPairRing W) :
    inputInfinityOverlapFromV W
      (algebraMap (InputInfinityPairRing W)
        (Localization.Away (inputInfinityPairLeft W (affineV W))) r) =
      inputInfinityOverlapMap W r :=
  IsLocalization.Away.awayToAwayRight_eq _ _ _

@[simp] theorem inputInfinityOverlapFromNew_pair (r : InputInfinityPairRing W) :
    inputInfinityOverlapFromNew W
      (algebraMap (InputInfinityPairRing W) (InputInfinityRing W) r) =
      inputInfinityOverlapMap W r :=
  IsLocalization.Away.awayToAwayLeft_eq _ _ _

def inputInfinityOverlapInvV : InputInfinityOverlapRing W :=
  inputInfinityOverlapFromV W
    (IsLocalization.Away.invSelf
      (S := Localization.Away (inputInfinityPairLeft W (affineV W)))
      (inputInfinityPairLeft W (affineV W)))

def inputInfinityOverlapInvE : InputInfinityOverlapRing W :=
  inputInfinityOverlapFromNew W (inputInfinityInverse W)

theorem inputInfinityOverlapInvV_spec :
    inputInfinityOverlapV W * inputInfinityOverlapInvV W = 1 :=
  infinityMappedInverse_spec (inputInfinityOverlapMap W) _
    (inputInfinityOverlapFromV W) (inputInfinityOverlapFromV_pair W)

theorem inputInfinityOverlapInvE_spec :
    inputInfinityOverlapE W * inputInfinityOverlapInvE W = 1 :=
  infinityMappedInverse_spec (inputInfinityOverlapMap W) _
    (inputInfinityOverlapFromNew W) (inputInfinityOverlapFromNew_pair W)

def inputInfinityOverlapD : InputInfinityOverlapRing W :=
  InputInfinityAlgebra.difference (inputInfinityOverlapU W)
    (inputInfinityOverlapV W) (inputInfinityOverlapX W)

def inputInfinityOverlapQ : InputInfinityOverlapRing W :=
  InputInfinityAlgebra.vertical (inputInfinityOverlapV W) (inputInfinityOverlapY W)

theorem inputInfinityOverlap_relation :
    inputInfinityOverlapV W * inputInfinityOverlapE W = inputInfinityOverlapD W ^ 3 := by
  have h := congrArg (inputInfinityOverlapMap W) (inputInfinityDenominator_identity W)
  simpa only [
    RingHom.map_mul (α := InputInfinityPairRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapMap W),
    RingHom.map_sub (α := InputInfinityPairRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapMap W),
    RingHom.map_pow (α := InputInfinityPairRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapMap W)] using! h

def inputInfinityOverlapInvD : InputInfinityOverlapRing W :=
  inputInfinityOverlapD W ^ 2 * inputInfinityOverlapInvV W * inputInfinityOverlapInvE W

theorem inputInfinityOverlapInvD_spec :
    inputInfinityOverlapD W * inputInfinityOverlapInvD W = 1 :=
  InputInfinityAlgebra.inverse_difference _ _ _ _ _
    (inputInfinityOverlapInvV_spec W) (inputInfinityOverlapInvE_spec W)
    (inputInfinityOverlap_relation W)

theorem inputInfinityOverlapE_eq :
    inputInfinityOverlapE W = InputInfinityAlgebra.denominator
      (W.map (inputInfinityOverlapBase W))
      (inputInfinityOverlapU W) (inputInfinityOverlapV W)
      (inputInfinityOverlapX W) (inputInfinityOverlapY W) := by
  simpa only [WeierstrassCurve.map_map] using!
    InputInfinityAlgebra.denominator_map
      (W.map (algebraMap A (InputInfinityPairRing W)))
      (inputInfinityPairLeft W (affineU W)) (inputInfinityPairLeft W (affineV W))
      (inputInfinityPairRight W (affineX W)) (inputInfinityPairRight W (affineY W))
      (inputInfinityOverlapMap W)

theorem inputInfinityOverlapCoordinates_eq (i : Fin 3) :
    inputInfinityOverlapMap W (inputInfinityCoordinates W i) =
      InputInfinityAlgebra.coordinates (W.map (inputInfinityOverlapBase W))
        (inputInfinityOverlapU W) (inputInfinityOverlapV W)
        (inputInfinityOverlapX W) (inputInfinityOverlapY W) i := by
  simpa only [WeierstrassCurve.map_map] using!
    InputInfinityAlgebra.coordinates_map
      (W.map (algebraMap A (InputInfinityPairRing W)))
      (inputInfinityPairLeft W (affineU W)) (inputInfinityPairLeft W (affineV W))
      (inputInfinityPairRight W (affineX W)) (inputInfinityPairRight W (affineY W))
      (inputInfinityOverlapMap W) i

theorem inputInfinityOverlapFirst_equation :
    (W.map (inputInfinityOverlapBase W)).toAffine.Equation
      (inputInfinityOverlapU W * inputInfinityOverlapInvV W) (inputInfinityOverlapInvV W) := by
  have h := yCoordinateRing_equation_map W (inputInfinityOverlapLeft W)
  have hb : (inputInfinityOverlapLeft W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) =
      inputInfinityOverlapBase W := RingHom.ext (inputInfinityOverlapLeft_base W)
  rw [hb] at h
  exact InputInfinityAlgebra.affine_of_yChart _ _ _ _ h (inputInfinityOverlapInvV_spec W)

private theorem inputInfinityOverlapFirst_relation :
    W.toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (inputInfinityOverlapBase W)
        (inputInfinityOverlapU W * inputInfinityOverlapInvV W))
      (inputInfinityOverlapInvV W) = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply, ← WeierstrassCurve.Affine.map_polynomial]
  exact inputInfinityOverlapFirst_equation W

def inputInfinityOverlapFirst : AffineCoordinateRing W →+* InputInfinityOverlapRing W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (inputInfinityOverlapBase W)
      (inputInfinityOverlapU W * inputInfinityOverlapInvV W))
    (inputInfinityOverlapInvV W) (inputInfinityOverlapFirst_relation W)

@[simp] theorem inputInfinityOverlapFirst_X :
    inputInfinityOverlapFirst W (affineX W) =
      inputInfinityOverlapU W * inputInfinityOverlapInvV W := by
  change AdjoinRoot.lift _ _ (inputInfinityOverlapFirst_relation W)
    (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem inputInfinityOverlapFirst_Y :
    inputInfinityOverlapFirst W (affineY W) = inputInfinityOverlapInvV W := by
  change AdjoinRoot.lift _ _ (inputInfinityOverlapFirst_relation W)
    (AdjoinRoot.root W.toAffine.polynomial) = _
  exact AdjoinRoot.lift_root _

@[simp] theorem inputInfinityOverlapFirst_base (a : A) :
    inputInfinityOverlapFirst W (algebraMap A (AffineCoordinateRing W) a) =
      inputInfinityOverlapBase W a := by
  change AdjoinRoot.lift _ _ (inputInfinityOverlapFirst_relation W)
    (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private def inputInfinityOverlapFirstAlg :
    AffineCoordinateRing W →ₐ[A] InputInfinityOverlapRing W where
  __ := inputInfinityOverlapFirst W
  commutes' := inputInfinityOverlapFirst_base W

private def inputInfinityOverlapSecondAlg :
    AffineCoordinateRing W →ₐ[A] InputInfinityOverlapRing W where
  __ := inputInfinityOverlapRight W
  commutes' := inputInfinityOverlapRight_base W

/-- The actual affine pair obtained by normalizing the first Y-chart input. -/
def inputInfinityOverlapPair : SecantPairRing W →+* InputInfinityOverlapRing W :=
  (Algebra.TensorProduct.lift (inputInfinityOverlapFirstAlg W)
    (inputInfinityOverlapSecondAlg W) (fun _ _ => mul_comm _ _)).toRingHom

@[simp] theorem inputInfinityOverlapPair_left (r : AffineCoordinateRing W) :
    inputInfinityOverlapPair W (tangentPairLeft W r) = inputInfinityOverlapFirst W r := by
  change Algebra.TensorProduct.lift (inputInfinityOverlapFirstAlg W)
    (inputInfinityOverlapSecondAlg W) (fun _ _ => mul_comm _ _) (r ⊗ₜ[A] 1) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

@[simp] theorem inputInfinityOverlapPair_right (r : AffineCoordinateRing W) :
    inputInfinityOverlapPair W (tangentPairRight W r) = inputInfinityOverlapRight W r := by
  change Algebra.TensorProduct.lift (inputInfinityOverlapFirstAlg W)
    (inputInfinityOverlapSecondAlg W) (fun _ _ => mul_comm _ _) (1 ⊗ₜ[A] r) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

@[simp] theorem inputInfinityOverlapPair_base (a : A) :
    inputInfinityOverlapPair W (algebraMap A (SecantPairRing W) a) =
      inputInfinityOverlapBase W a := by
  change inputInfinityOverlapPair W
    (tangentPairLeft W (algebraMap A (AffineCoordinateRing W) a)) = _
  rw [inputInfinityOverlapPair_left, inputInfinityOverlapFirst_base]

theorem inputInfinityOverlapPair_difference :
    inputInfinityOverlapPair W (secantDifference W) =
      inputInfinityOverlapU W * inputInfinityOverlapInvV W - inputInfinityOverlapX W := by
  change inputInfinityOverlapPair W
    (tangentPairLeft W (affineX W) - tangentPairRight W (affineX W)) = _
  rw [RingHom.map_sub (α := SecantPairRing W) (β := InputInfinityOverlapRing W)
    (inputInfinityOverlapPair W), inputInfinityOverlapPair_left, inputInfinityOverlapPair_right,
    inputInfinityOverlapFirst_X]
  rfl

theorem inputInfinityOverlapPair_difference_inverse :
    inputInfinityOverlapPair W (secantDifference W) *
      (inputInfinityOverlapV W * inputInfinityOverlapInvD W) = 1 := by
  rw [inputInfinityOverlapPair_difference]
  exact InputInfinityAlgebra.inverse_affine_difference _ _ _ _ _
    (inputInfinityOverlapInvV_spec W) (inputInfinityOverlapInvD_spec W)

/-- The actual secant localization map on precisely D(vE). -/
def inputInfinityOverlapFromSecant : SecantRing W →+* InputInfinityOverlapRing W :=
  Localization.awayLift (inputInfinityOverlapPair W) (secantDifference W)
    (isUnit_iff_exists_inv.mpr
      ⟨inputInfinityOverlapV W * inputInfinityOverlapInvD W,
        inputInfinityOverlapPair_difference_inverse W⟩)

@[simp] theorem inputInfinityOverlapFromSecant_pair (r : SecantPairRing W) :
    inputInfinityOverlapFromSecant W
      (algebraMap (SecantPairRing W) (SecantRing W) r) = inputInfinityOverlapPair W r :=
  IsLocalization.Away.lift_eq (S := SecantRing W) (secantDifference W)
    (isUnit_iff_exists_inv.mpr
      ⟨inputInfinityOverlapV W * inputInfinityOverlapInvD W,
        inputInfinityOverlapPair_difference_inverse W⟩) r

@[simp] theorem inputInfinityOverlapFromSecant_left (r : AffineCoordinateRing W) :
    inputInfinityOverlapFromSecant W (secantLeft W r) = inputInfinityOverlapFirst W r := by
  change inputInfinityOverlapFromSecant W
    (algebraMap (SecantPairRing W) (SecantRing W) (tangentPairLeft W r)) = _
  rw [inputInfinityOverlapFromSecant_pair, inputInfinityOverlapPair_left]

@[simp] theorem inputInfinityOverlapFromSecant_right (r : AffineCoordinateRing W) :
    inputInfinityOverlapFromSecant W (secantRight W r) = inputInfinityOverlapRight W r := by
  change inputInfinityOverlapFromSecant W
    (algebraMap (SecantPairRing W) (SecantRing W) (tangentPairRight W r)) = _
  rw [inputInfinityOverlapFromSecant_pair, inputInfinityOverlapPair_right]

@[simp] theorem inputInfinityOverlapFromSecant_base (a : A) :
    inputInfinityOverlapFromSecant W (secantBaseMap W a) = inputInfinityOverlapBase W a := by
  change inputInfinityOverlapFromSecant W
    (algebraMap (SecantPairRing W) (SecantRing W) (algebraMap A (SecantPairRing W) a)) = _
  rw [inputInfinityOverlapFromSecant_pair, inputInfinityOverlapPair_base]

theorem inputInfinityOverlapFromSecant_inverse :
    inputInfinityOverlapFromSecant W (secantInverse W) =
      inputInfinityOverlapV W * inputInfinityOverlapInvD W := by
  exact InputInfinityAlgebra.inverse_unique _ _ _
    (infinityMappedInverse_spec (inputInfinityOverlapPair W) (secantDifference W)
      (inputInfinityOverlapFromSecant W) (inputInfinityOverlapFromSecant_pair W))
    (inputInfinityOverlapPair_difference_inverse W)

theorem inputInfinityOverlapFromSecant_slope :
    inputInfinityOverlapFromSecant W (secantSlope W) =
      inputInfinityOverlapQ W * inputInfinityOverlapInvD W := by
  simp only [secantSlope,
    RingHom.map_mul (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    RingHom.map_sub (α := SecantRing W) (β := InputInfinityOverlapRing W)
      (inputInfinityOverlapFromSecant W),
    inputInfinityOverlapFromSecant_left, inputInfinityOverlapFromSecant_right,
    inputInfinityOverlapFirst_Y, inputInfinityOverlapFromSecant_inverse]
  exact InputInfinityAlgebra.slope_normalize _ _ _ _ (inputInfinityOverlapInvV_spec W)

end VasiuICM.WeierstrassCubic
