import RequestProject.Vasiu.WeierstrassCubicSecantRegularity

/-! # The actual iterated secant localization

The first two inputs form the original secant chart. The third is an
independent copy of the original affine quotient. Its X-coordinate minus
the first sum is regular by the actual coefficient-base-change equivalence.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

abbrev DoubleSecantTensor := AffineBaseChangeTensor W (SecantRing W)

private instance doubleSecantTensor_commRing : CommRing (DoubleSecantTensor W) :=
  inferInstanceAs (CommRing (AffineBaseChangeTensor W (SecantRing W)))

private instance doubleSecantTensor_algebra : Algebra A (DoubleSecantTensor W) :=
  inferInstanceAs (Algebra A (AffineBaseChangeTensor W (SecantRing W)))

private instance doubleSecantTensor_secantAlgebra : Algebra (SecantRing W) (DoubleSecantTensor W) :=
  inferInstanceAs (Algebra (SecantRing W) (AffineBaseChangeTensor W (SecantRing W)))

def doubleSecantDifference : DoubleSecantTensor W :=
  Algebra.TensorProduct.includeRight (R := A) (A := SecantRing W)
    (B := AffineCoordinateRing W) (affineX W) -
    algebraMap (SecantRing W) (DoubleSecantTensor W) (secantSumX W)

theorem doubleSecantDifference_isRegular : IsRegular (doubleSecantDifference W) :=
  affineBaseChangeX_sub_isRegular W (SecantRing W) (secantSumX W)

abbrev DoubleSecantRing := Localization.Away (doubleSecantDifference W)

def doubleSecantMap : DoubleSecantTensor W →+* DoubleSecantRing W := algebraMap _ _

theorem doubleSecant_localization_injective : Function.Injective (doubleSecantMap W) :=
  IsLocalization.injective (M := Submonoid.powers (doubleSecantDifference W)) _
    (Submonoid.powers_le.mpr (doubleSecantDifference_isRegular W).mem_nonZeroDivisors)

def doubleSecantFirst : SecantRing W →+* DoubleSecantRing W :=
  (doubleSecantMap W).comp (Algebra.TensorProduct.includeLeftRingHom
    (R := A) (A := SecantRing W) (B := AffineCoordinateRing W))

def doubleSecantThird : AffineCoordinateRing W →+* DoubleSecantRing W :=
  (doubleSecantMap W).comp (Algebra.TensorProduct.includeRight
    (R := A) (A := SecantRing W) (B := AffineCoordinateRing W)).toRingHom

def doubleSecantBase : A →+* DoubleSecantRing W := algebraMap A (DoubleSecantRing W)

theorem secantBaseMap_eq_algebraMap : secantBaseMap W = algebraMap A (SecantRing W) :=
  (IsScalarTower.algebraMap_eq A (SecantPairRing W) (SecantRing W)).symm

@[simp] theorem doubleSecantFirst_base (a : A) :
    doubleSecantFirst W (secantBaseMap W a) = doubleSecantBase W a := by
  rw [secantBaseMap_eq_algebraMap]
  change algebraMap (DoubleSecantTensor W) (DoubleSecantRing W)
    (algebraMap A (DoubleSecantTensor W) a) = algebraMap A (DoubleSecantRing W) a
  exact (IsScalarTower.algebraMap_apply A (DoubleSecantTensor W) (DoubleSecantRing W) a).symm

@[simp] theorem doubleSecantThird_base (a : A) :
    doubleSecantThird W (algebraMap A (AffineCoordinateRing W) a) = doubleSecantBase W a := by
  change doubleSecantMap W (Algebra.TensorProduct.includeRight
    (R := A) (A := SecantRing W) (B := AffineCoordinateRing W)
    (algebraMap A (AffineCoordinateRing W) a)) = _
  rw [AlgHom.commutes]
  exact (IsScalarTower.algebraMap_apply A (DoubleSecantTensor W) (DoubleSecantRing W) a).symm

private def doubleSecantSumAlg : AffineCoordinateRing W →ₐ[A] DoubleSecantRing W where
  __ := (doubleSecantFirst W).comp (secantSumRingHom W)
  commutes' a := by
    change doubleSecantFirst W (secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a)) = _
    rw [secantSumRingHom_base, doubleSecantFirst_base]
    rfl

private def doubleSecantThirdAlg : AffineCoordinateRing W →ₐ[A] DoubleSecantRing W where
  __ := doubleSecantThird W
  commutes' := doubleSecantThird_base W

def doubleSecantOuterPair : SecantPairRing W →+* DoubleSecantRing W :=
  (Algebra.TensorProduct.lift (doubleSecantSumAlg W) (doubleSecantThirdAlg W)
    (fun b₁ b₂ => Commute.all (doubleSecantSumAlg W b₁) (doubleSecantThirdAlg W b₂))).toRingHom

@[simp] theorem doubleSecantOuterPair_left (b : AffineCoordinateRing W) :
    doubleSecantOuterPair W (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b) =
      doubleSecantFirst W (secantSumRingHom W b) := by
  change Algebra.TensorProduct.lift (doubleSecantSumAlg W) (doubleSecantThirdAlg W)
    (fun b₁ b₂ => Commute.all (doubleSecantSumAlg W b₁) (doubleSecantThirdAlg W b₂))
      (b ⊗ₜ[A] (1 : AffineCoordinateRing W)) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

@[simp] theorem doubleSecantOuterPair_right (b : AffineCoordinateRing W) :
    doubleSecantOuterPair W (Algebra.TensorProduct.includeRight
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b) =
      doubleSecantThird W b := by
  change Algebra.TensorProduct.lift (doubleSecantSumAlg W) (doubleSecantThirdAlg W)
    (fun b₁ b₂ => Commute.all (doubleSecantSumAlg W b₁) (doubleSecantThirdAlg W b₂))
      ((1 : AffineCoordinateRing W) ⊗ₜ[A] b) = _
  simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

theorem doubleSecantOuterPair_difference :
    doubleSecantOuterPair W (secantDifference W) =
      -(doubleSecantMap W (doubleSecantDifference W)) := by
  change doubleSecantOuterPair W
    (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) (affineX W) -
      Algebra.TensorProduct.includeRight
        (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) (affineX W)) = _
  rw [RingHom.map_sub (α := SecantPairRing W) (β := DoubleSecantRing W) (doubleSecantOuterPair W),
    doubleSecantOuterPair_left,
    doubleSecantOuterPair_right, secantSumRingHom_X]
  simp only [doubleSecantDifference,
    RingHom.map_sub (α := DoubleSecantTensor W) (β := DoubleSecantRing W) (doubleSecantMap W), neg_sub]
  rfl

def doubleSecantOuter : SecantRing W →+* DoubleSecantRing W :=
  Localization.awayLift (doubleSecantOuterPair W) (secantDifference W) (by
    rw [doubleSecantOuterPair_difference]
    exact (IsLocalization.Away.algebraMap_isUnit
      (S := DoubleSecantRing W) (doubleSecantDifference W)).neg)

@[simp] theorem doubleSecantOuter_map (b : SecantPairRing W) :
    doubleSecantOuter W (algebraMap (SecantPairRing W) (SecantRing W) b) =
      doubleSecantOuterPair W b := by
  unfold doubleSecantOuter
  exact IsLocalization.Away.lift_eq _ _ _

@[simp] theorem doubleSecantOuter_left (b : AffineCoordinateRing W) :
    doubleSecantOuter W (secantLeft W b) = doubleSecantFirst W (secantSumRingHom W b) := by
  change doubleSecantOuter W (algebraMap (SecantPairRing W) (SecantRing W)
    (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b)) = _
  rw [doubleSecantOuter_map, doubleSecantOuterPair_left]

@[simp] theorem doubleSecantOuter_right (b : AffineCoordinateRing W) :
    doubleSecantOuter W (secantRight W b) = doubleSecantThird W b := by
  change doubleSecantOuter W (algebraMap (SecantPairRing W) (SecantRing W)
    (Algebra.TensorProduct.includeRight
      (R := A) (A := AffineCoordinateRing W) (B := AffineCoordinateRing W) b)) = _
  rw [doubleSecantOuter_map, doubleSecantOuterPair_right]

@[simp] theorem doubleSecantOuter_base (a : A) :
    doubleSecantOuter W (secantBaseMap W a) = doubleSecantBase W a := by
  rw [← secantLeft_base W a, doubleSecantOuter_left,
    secantSumRingHom_base, doubleSecantFirst_base]

end VasiuICM.WeierstrassCubic
