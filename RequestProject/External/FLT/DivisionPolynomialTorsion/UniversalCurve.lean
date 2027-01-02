/-
Adapted from anthropics/fermats-last-theorem, Apache-2.0.
Pinned commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
Upstream path: Definitions/Def_WeierstrassCurve_EDSEngine.lean
Upstream lines: 1000-1180
Modified 2026-10-08: Split into bounded modules; replace compatibility import with Mathlib 4.28 aliases.
Copyright/attribution notices: LICENSE, NOTICE, ATTRIBUTION.md in this directory.
-/
import RequestProject.Reuse.AffinePointNotationCompat
import RequestProject.External.FLT.DivisionPolynomialTorsion.EDSCore

section PortEllSequenceUniversal

noncomputable section

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

inductive CoeffFLT : Type | A₁ : CoeffFLT | A₂ : CoeffFLT | A₃ : CoeffFLT | A₄ : CoeffFLT | A₆ : CoeffFLT

namespace Affine.CoordinateRing

lemma algebraMap_injective_FLT {R : Type*} [CommRing R] (W : Affine R) :
    Function.Injective (algebraMap R W.CoordinateRing) := by
  have h : Function.Injective (algebraMap (Polynomial R) W.CoordinateRing) :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ And.left <|
      smul_basis_eq_zero (W' := W) (q := 0) <| by
        rw [smul, smul, mul_one, Polynomial.C_0, map_zero, zero_mul, add_zero]
        exact hp
  exact h.comp Polynomial.C_injective

end Affine.CoordinateRing

namespace UnivFLT

open scoped Polynomial Polynomial.Bivariate
open CoeffFLT

open MvPolynomial (X) in

def curve : Affine (MvPolynomial CoeffFLT ℤ) :=
  { a₁ := X A₁, a₂ := X A₂, a₃ := X A₃, a₄ := X A₄, a₆ := X A₆ }

lemma Δ_curve_ne_zero : curve.Δ ≠ 0 := fun h ↦ by
  simp_rw [Δ, b₂, b₄, b₆, b₈, curve] at h
  apply_fun MvPolynomial.eval (CoeffFLT.rec 0 0 0 0 1) at h
  simp at h

abbrev Poly : Type := (MvPolynomial CoeffFLT ℤ)[X][Y]

protected abbrev Ring : Type := curve.CoordinateRing

protected abbrev Field : Type := FractionRing UnivFLT.Ring

instance : CommRing Poly := inferInstanceAs (CommRing (MvPolynomial CoeffFLT ℤ)[X][Y])

lemma Poly.two_ne_zero : (2 : Poly) ≠ 0 :=
  Polynomial.C_ne_zero.mpr <| Polynomial.C_ne_zero.mpr fun h ↦ two_ne_zero' (α := ℤ) <|
    MvPolynomial.C_injective _ _ <| by rwa [← MvPolynomial.C_0] at h

def polyToField : Poly →+* UnivFLT.Field := (algebraMap UnivFLT.Ring _).comp <| AdjoinRoot.mk _

lemma polyToField_apply (p : Poly) :
    polyToField p = algebraMap UnivFLT.Ring _ (AdjoinRoot.mk _ p) := rfl

lemma algebraMap_field_eq_comp :
    algebraMap (MvPolynomial CoeffFLT ℤ) UnivFLT.Field = polyToField.comp (algebraMap _ _) := rfl

lemma algebraMap_ring_eq_comp :
    algebraMap (MvPolynomial CoeffFLT ℤ) UnivFLT.Ring = (AdjoinRoot.mk _).comp (algebraMap _ _) :=
  rfl

@[simp] lemma polyToField_polynomial : polyToField curve.polynomial = 0 := by
  rw [polyToField_apply, AdjoinRoot.mk_self, map_zero]

lemma algebraMap_field_injective :
    Function.Injective (algebraMap (MvPolynomial CoeffFLT ℤ) UnivFLT.Field) :=
  (IsFractionRing.injective UnivFLT.Ring UnivFLT.Field).comp
    (Affine.CoordinateRing.algebraMap_injective_FLT _)

abbrev pointedCurve : WeierstrassCurve UnivFLT.Field :=
  baseChange curve UnivFLT.Field

instance : pointedCurve.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by

    simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
      using Δ_curve_ne_zero

open Polynomial in
lemma equation_point : pointedCurve.toAffine.Equation (polyToField (C X)) (polyToField Y) := by
  simp_rw [Affine.Equation, pointedCurve, baseChange, algebraMap_field_eq_comp, ← map_map,
    Affine.map_polynomial, map_mapRingHom_evalEval, evalEval, eval_map,
    eval_C_X_eval₂_map_C_X, polyToField_polynomial]

open Polynomial Affine in
def Affine.point : curve⟮UnivFLT.Field⟯ :=
  .some (x := polyToField (C X)) (y := polyToField Y)
    ((pointedCurve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero
      (by simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
        using Δ_curve_ne_zero)).mp equation_point)

def Jacobian.point : Jacobian.Point (WeierstrassCurve.baseChange curve UnivFLT.Field) :=
  Jacobian.Point.fromAffine Affine.point

open Polynomial (CC)

@[simp] lemma pointedCurve_a₁ : pointedCurve.a₁ = polyToField (CC curve.a₁) := rfl
@[simp] lemma pointedCurve_a₂ : pointedCurve.a₂ = polyToField (CC curve.a₂) := rfl
@[simp] lemma pointedCurve_a₃ : pointedCurve.a₃ = polyToField (CC curve.a₃) := rfl
@[simp] lemma pointedCurve_a₄ : pointedCurve.a₄ = polyToField (CC curve.a₄) := rfl
@[simp] lemma pointedCurve_a₆ : pointedCurve.a₆ = polyToField (CC curve.a₆) := rfl

abbrev curvePoly : WeierstrassCurve Poly := WeierstrassCurve.baseChange curve Poly

abbrev curveRing : WeierstrassCurve UnivFLT.Ring :=
  WeierstrassCurve.baseChange curve UnivFLT.Ring

abbrev curveField : WeierstrassCurve UnivFLT.Field :=
  WeierstrassCurve.baseChange curve UnivFLT.Field

lemma curveField_eq : curveField = pointedCurve := rfl

end UnivFLT

def intCusp : Affine ℤ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }

lemma cusp_equation_one_one_FLT : intCusp.Equation 1 1 := by
  simp [Affine.Equation, Affine.polynomial, intCusp, Polynomial.evalEval]

open UnivFLT
variable {R} [CommRing R] (W : WeierstrassCurve R)

def specializeFLT : MvPolynomial CoeffFLT ℤ →+* R :=
  (MvPolynomial.aeval <| CoeffFLT.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆).toRingHom

lemma map_specializeFLT : WeierstrassCurve.map UnivFLT.curve W.specializeFLT = W := by
  simp [specializeFLT, curve, map]

namespace UnivFLT

variable (x y : R)

open Polynomial (eval₂RingHom) in

def polyEval : Poly →+* R := eval₂RingHom (eval₂RingHom W.specializeFLT x) y

open Polynomial in
lemma polyEval_apply (p : Poly) :
    polyEval W x y p = (p.map <| mapRingHom W.specializeFLT).evalEval x y :=
  eval₂_eval₂RingHom_apply _ _ _ _

variable {W x y} (eqn : Affine.Equation W x y)

open Polynomial in

def ringEval : UnivFLT.Ring →+* R :=
  AdjoinRoot.lift (eval₂RingHom W.specializeFLT x) y <| by
    simp_rw [← coe_eval₂RingHom, eval₂RingHom_eval₂RingHom, RingHom.comp_apply, coe_mapRingHom]

    rw [← Affine.map_polynomial]
    simpa only [map_specializeFLT, Affine.Equation, evalEval, coe_evalRingHom] using! eqn

lemma ringEval_mk (p : Poly) : ringEval eqn (AdjoinRoot.mk _ p) = polyEval W x y p :=
  AdjoinRoot.lift_mk _ p

lemma ringEval_comp_mk : (ringEval eqn).comp (AdjoinRoot.mk _) = polyEval W x y :=
  RingHom.ext (ringEval_mk eqn)

lemma polyEval_comp_eq_specialize : (polyEval W x y).comp (algebraMap _ _) = W.specializeFLT := by
  ext <;> simp [polyEval] <;> erw [Polynomial.eval₂_C] <;> simp

lemma ringEval_comp_eq_specialize : (ringEval eqn).comp (algebraMap _ _) = W.specializeFLT := by
  rw [algebraMap_ring_eq_comp, ← RingHom.comp_assoc, ringEval_comp_mk, polyEval_comp_eq_specialize]

protected lemma Field.two_ne_zero : (2 : UnivFLT.Field) ≠ 0 := by
  rw [← map_ofNat (algebraMap UnivFLT.Ring _), map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h; replace h := congr(ringEval cusp_equation_one_one_FLT $h)
  rw [map_ofNat, map_zero] at h; cases h

lemma curveRing_map_ringEval : curveRing.map (ringEval eqn) = W := by
  rw [curveRing, WeierstrassCurve.baseChange, map_map, ringEval_comp_eq_specialize, map_specializeFLT]

end UnivFLT

end WeierstrassCurve

end

end PortEllSequenceUniversal
