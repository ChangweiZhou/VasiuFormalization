import RequestProject.Vasiu.WeierstrassCubicNegationAlgebra
import RequestProject.Vasiu.WeierstrassCubicAffineRegularity

/-! # Coefficient base change for the actual affine quotient

The equivalence is constructed from the actual coordinate-ring universal
property in both directions. It transfers the regularity of a fresh X-c to
the actual tensor product, including when the coefficient algebra is nonreduced.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open scoped TensorProduct Polynomial
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)
variable (R : Type u) [CommRing R] [Algebra A R]

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


abbrev BaseChangedAffineRing := AffineCoordinateRing (W.map (algebraMap A R))
abbrev AffineBaseChangeTensor :=
  letI : Module A (AffineCoordinateRing W) :=
    @Algebra.toModule A (AffineCoordinateRing W)
      (inferInstance : CommSemiring A) (inferInstance : Semiring (AffineCoordinateRing W))
      (inferInstance : Algebra A (AffineCoordinateRing W))
  R ⊗[A] AffineCoordinateRing W

private instance affineBaseChangeTensor_commRing : CommRing (AffineBaseChangeTensor W R) :=
  Algebra.TensorProduct.instCommRing (R := A) (A := R) (B := AffineCoordinateRing W)

private instance affineBaseChangeTensor_algebra : Algebra A (AffineBaseChangeTensor W R) :=
  Algebra.TensorProduct.instAlgebra (R := A) (A := R) (B := AffineCoordinateRing W)

private instance affineBaseChangeTensor_leftAlgebra : Algebra R (AffineBaseChangeTensor W R) :=
  Algebra.TensorProduct.leftAlgebra (R := A) (S := R) (A := R) (B := AffineCoordinateRing W)

private theorem affineBaseChange_equation :
    (W.map (algebraMap A (BaseChangedAffineRing W R))).toAffine.Equation
      (affineX (W.map (algebraMap A R))) (affineY (W.map (algebraMap A R))) := by
  have h := affineCoordinateRing_equation_map (W.map (algebraMap A R)) (RingHom.id _)
  simpa only [RingHom.id_comp, RingHom.id_apply, WeierstrassCurve.map_map,
    ← IsScalarTower.algebraMap_eq A R (BaseChangedAffineRing W R)] using h

def affineBaseChangeOriginal : AffineCoordinateRing W →ₐ[A] BaseChangedAffineRing W R where
  __ := negationAffineLift W (algebraMap A (BaseChangedAffineRing W R))
    (affineX (W.map (algebraMap A R))) (affineY (W.map (algebraMap A R)))
    (affineBaseChange_equation W R)
  commutes' a := negationAffineLift_base W (algebraMap A (BaseChangedAffineRing W R))
    (affineX (W.map (algebraMap A R))) (affineY (W.map (algebraMap A R)))
    (affineBaseChange_equation W R) a

@[simp] theorem affineBaseChangeOriginal_X :
    affineBaseChangeOriginal W R (affineX W) = affineX (W.map (algebraMap A R)) :=
  negationAffineLift_X W (algebraMap A (BaseChangedAffineRing W R))
    (affineX (W.map (algebraMap A R))) (affineY (W.map (algebraMap A R)))
    (affineBaseChange_equation W R)

@[simp] theorem affineBaseChangeOriginal_Y :
    affineBaseChangeOriginal W R (affineY W) = affineY (W.map (algebraMap A R)) :=
  negationAffineLift_Y W (algebraMap A (BaseChangedAffineRing W R))
    (affineX (W.map (algebraMap A R))) (affineY (W.map (algebraMap A R)))
    (affineBaseChange_equation W R)

def affineBaseChangeForward : AffineBaseChangeTensor W R →ₐ[R] BaseChangedAffineRing W R :=
  Algebra.TensorProduct.lift (Algebra.ofId R (BaseChangedAffineRing W R))
    (affineBaseChangeOriginal W R) (fun r b => Commute.all
      (algebraMap R (BaseChangedAffineRing W R) r) (affineBaseChangeOriginal W R b))

@[simp] theorem affineBaseChangeForward_left (r : R) :
    affineBaseChangeForward W R
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (B := AffineCoordinateRing W) r) =
      algebraMap R (BaseChangedAffineRing W R) r := by
  simp only [affineBaseChangeForward, Algebra.TensorProduct.includeLeftRingHom_apply,
    Algebra.TensorProduct.lift_tmul, map_one, Algebra.ofId_apply]
  exact mul_one (algebraMap R (BaseChangedAffineRing W R) r)

@[simp] theorem affineBaseChangeForward_right (b : AffineCoordinateRing W) :
    affineBaseChangeForward W R
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) b) =
      affineBaseChangeOriginal W R b := by
  simp only [affineBaseChangeForward, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one]
  exact one_mul (affineBaseChangeOriginal W R b)

private theorem affineBaseChange_tensor_equation :
    ((W.map (algebraMap A R)).map (algebraMap R (AffineBaseChangeTensor W R))).toAffine.Equation
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W))
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineY W)) := by
  have h := affineCoordinateRing_equation_map W
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W)).toRingHom
  have hb : (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W)).toRingHom.comp
      (algebraMap A (AffineCoordinateRing W)) = algebraMap A (AffineBaseChangeTensor W R) := by
    ext a
    exact (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W)).commutes a
  rw [hb] at h
  simpa only [WeierstrassCurve.map_map,
    ← IsScalarTower.algebraMap_eq A R (AffineBaseChangeTensor W R)] using! h

def affineBaseChangeBackward : BaseChangedAffineRing W R →+* AffineBaseChangeTensor W R :=
  negationAffineLift (W.map (algebraMap A R)) (algebraMap R (AffineBaseChangeTensor W R))
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W))
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineY W))
    (affineBaseChange_tensor_equation W R)

@[simp] theorem affineBaseChangeBackward_X :
    affineBaseChangeBackward W R (affineX (W.map (algebraMap A R))) =
      Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W) :=
  negationAffineLift_X (W.map (algebraMap A R)) (algebraMap R (AffineBaseChangeTensor W R))
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W))
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineY W))
    (affineBaseChange_tensor_equation W R)

@[simp] theorem affineBaseChangeBackward_Y :
    affineBaseChangeBackward W R (affineY (W.map (algebraMap A R))) =
      Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineY W) :=
  negationAffineLift_Y (W.map (algebraMap A R)) (algebraMap R (AffineBaseChangeTensor W R))
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W))
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineY W))
    (affineBaseChange_tensor_equation W R)

@[simp] theorem affineBaseChangeBackward_base (r : R) :
    affineBaseChangeBackward W R (algebraMap R (BaseChangedAffineRing W R) r) =
      algebraMap R (AffineBaseChangeTensor W R) r :=
  negationAffineLift_base (W.map (algebraMap A R)) (algebraMap R (AffineBaseChangeTensor W R))
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W))
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineY W))
    (affineBaseChange_tensor_equation W R) r

theorem affineBaseChangeBackward_original :
    (affineBaseChangeBackward W R).comp (affineBaseChangeOriginal W R).toRingHom =
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W)).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change affineBaseChangeBackward W R (affineBaseChangeOriginal W R
        (algebraMap A (AffineCoordinateRing W) a)) =
        Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W)
          (algebraMap A (AffineCoordinateRing W) a)
      rw [AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply A R (BaseChangedAffineRing W R),
        affineBaseChangeBackward_base]
      exact (IsScalarTower.algebraMap_apply A R (AffineBaseChangeTensor W R) a).symm
    · change affineBaseChangeBackward W R (affineBaseChangeOriginal W R (affineX W)) = _
      simp only [affineBaseChangeOriginal_X, affineBaseChangeBackward_X]
      rfl
  · change affineBaseChangeBackward W R (affineBaseChangeOriginal W R (affineY W)) = _
    simp only [affineBaseChangeOriginal_Y, affineBaseChangeBackward_Y]
    rfl

theorem affineBaseChangeBackward_forward :
    (affineBaseChangeBackward W R).comp (affineBaseChangeForward W R).toRingHom =
      RingHom.id (AffineBaseChangeTensor W R) := by
  apply Algebra.TensorProduct.ringHom_ext (R := A) (A := R) (B := AffineCoordinateRing W)
  · apply RingHom.ext
    intro r
    change affineBaseChangeBackward W R (affineBaseChangeForward W R
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := R) (B := AffineCoordinateRing W) r)) = _
    rw [affineBaseChangeForward_left, affineBaseChangeBackward_base]
    rfl
  · apply RingHom.ext
    intro b
    change affineBaseChangeBackward W R (affineBaseChangeForward W R
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) b)) = _
    rw [affineBaseChangeForward_right]
    exact RingHom.congr_fun (affineBaseChangeBackward_original W R) b

theorem affineBaseChangeForward_backward :
    (affineBaseChangeForward W R).toRingHom.comp (affineBaseChangeBackward W R) =
      RingHom.id (BaseChangedAffineRing W R) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro r
      change affineBaseChangeForward W R (affineBaseChangeBackward W R
        (algebraMap R (BaseChangedAffineRing W R) r)) = _
      rw [affineBaseChangeBackward_base, AlgHom.commutes]
      rfl
    · change affineBaseChangeForward W R (affineBaseChangeBackward W R
        (affineX (W.map (algebraMap A R)))) = _
      rw [affineBaseChangeBackward_X, affineBaseChangeForward_right, affineBaseChangeOriginal_X]
      rfl
  · change affineBaseChangeForward W R (affineBaseChangeBackward W R
      (affineY (W.map (algebraMap A R)))) = _
    rw [affineBaseChangeBackward_Y, affineBaseChangeForward_right, affineBaseChangeOriginal_Y]
    rfl

/-- The actual affine Weierstrass coordinate quotient commutes with coefficient base change. -/
def affineBaseChangeRingEquiv : AffineBaseChangeTensor W R ≃+* BaseChangedAffineRing W R :=
  RingEquiv.ofRingHom (affineBaseChangeForward W R).toRingHom (affineBaseChangeBackward W R)
    (affineBaseChangeForward_backward W R) (affineBaseChangeBackward_forward W R)

/-- A fresh affine X-coordinate minus any coefficient is regular in the actual tensor ring. -/
theorem affineBaseChangeX_sub_isRegular (c : R) :
    IsRegular (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W) -
      algebraMap R (AffineBaseChangeTensor W R) c) := by
  let e := affineBaseChangeRingEquiv W R
  have hr : IsRegular (e (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W) -
      algebraMap R (AffineBaseChangeTensor W R) c)) := by
    change IsRegular (affineBaseChangeForward W R
      (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W) -
        algebraMap R (AffineBaseChangeTensor W R) c))
    rw [map_sub, affineBaseChangeForward_right, affineBaseChangeOriginal_X, AlgHom.commutes]
    exact affineX_sub_base_isRegular (W.map (algebraMap A R)) c
  constructor
  · intro x y h
    apply e.injective
    apply hr.left
    simpa only [e.map_mul] using! congrArg e h
  · intro x y h
    apply e.injective
    apply hr.right
    simpa only [e.map_mul] using! congrArg e h

theorem affineBaseChangeX_sub_localization_injective (c : R) :
    Function.Injective (algebraMap (AffineBaseChangeTensor W R)
      (Localization.Away (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W) -
        algebraMap R (AffineBaseChangeTensor W R) c))) :=
  IsLocalization.injective (M := Submonoid.powers
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := AffineCoordinateRing W) (affineX W) -
      algebraMap R (AffineBaseChangeTensor W R) c)) _
    (Submonoid.powers_le.mpr (affineBaseChangeX_sub_isRegular W R c).mem_nonZeroDivisors)

end VasiuICM.WeierstrassCubic
