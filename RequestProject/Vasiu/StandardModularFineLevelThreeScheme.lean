import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The explicit fine level-three modular scheme

This module constructs the algebraic side of the standard full-level-three
modular presentation over `ℚ`.  Its affine coordinate algebra starts with

`ℚ[B,C] / (B³ - (B+C)³)`

and inverts `C`, `a₃`, and `a₁³ - 27a₃`, where
`a₁ = 3C - 1` and `a₃ = -3C² - B - 3BC`.  Over that fixed nonzero ring it
constructs the universal Weierstrass equation

`Y² + a₁XY + a₃Y = X³`

and the two level sections `(0,0)` and `(C,B+C)`.  The discriminant is a unit,
both sections lie on the curve and on its three-division polynomial, and the
sections are distinct.

This is a concrete scheme and family, independent of
`ModelGeometryBoundary.genericShimuraVariety`.  The remaining canonical-model
edge is to prove its moduli characterization and identify its complex points
with the exact represented adelic quotient, together with algebraic Hecke
equivariance, all-special-pair reciprocity, and uniqueness.  Those conclusions
are not asserted here.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open CategoryTheory AlgebraicGeometry

noncomputable section

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

abbrev PolynomialRing := MvPolynomial (Fin 2) ℚ

def bPolynomial : PolynomialRing := MvPolynomial.X 0
def cPolynomial : PolynomialRing := MvPolynomial.X 1

def levelRelation : PolynomialRing :=
  bPolynomial ^ 3 - (bPolynomial + cPolynomial) ^ 3

def levelIdeal : Ideal PolynomialRing := Ideal.span {levelRelation}

abbrev AffineRing := PolynomialRing ⧸ levelIdeal

-- Mathlib Dec 2026: with all of Mathlib imported, every `+` on `CoordinateRing` (an Ore
-- localization of `AffineRing`) searched `DistribMulAction AffineRing AffineRing` through module
-- and algebra instances for minutes; this is the self-action, given once.
noncomputable instance affineRing_distribMulActionSelf : DistribMulAction AffineRing AffineRing :=
  (Semiring.toModule : Module AffineRing AffineRing).toDistribMulAction

def bBase : AffineRing := Ideal.Quotient.mk levelIdeal bPolynomial
def cBase : AffineRing := Ideal.Quotient.mk levelIdeal cPolynomial

def a1Base : AffineRing := 3 * cBase - 1
def a3Base : AffineRing := -3 * cBase ^ 2 - bBase - 3 * bBase * cBase
def smoothFactorBase : AffineRing := a1Base ^ 3 - 27 * a3Base

def denominatorBase : AffineRing := cBase * a3Base * smoothFactorBase

abbrev CoordinateRing := Localization.Away denominatorBase

def b : CoordinateRing := algebraMap AffineRing CoordinateRing bBase
def c : CoordinateRing := algebraMap AffineRing CoordinateRing cBase
def a1 : CoordinateRing := algebraMap AffineRing CoordinateRing a1Base
def a3 : CoordinateRing := algebraMap AffineRing CoordinateRing a3Base
def smoothFactor : CoordinateRing :=
  algebraMap AffineRing CoordinateRing smoothFactorBase

/-- The full-level-three relation in the affine quotient ring. -/
theorem base_relation : bBase ^ 3 = (bBase + cBase) ^ 3 := by
  have hmem : levelRelation ∈ levelIdeal :=
    Ideal.subset_span (Set.mem_singleton levelRelation)
  have hzero : (Ideal.Quotient.mk levelIdeal) levelRelation = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  simpa [levelRelation, bBase, cBase] using! sub_eq_zero.mp hzero

/-- The same relation in the localized fine-level coordinate ring. -/
theorem coordinate_relation : b ^ 3 = (b + c) ^ 3 := by
  have h := congrArg
    (fun x : AffineRing => algebraMap AffineRing CoordinateRing x)
    base_relation
  simpa only [b, c, map_pow, map_add] using! h

/-- The fixed rational affine scheme defined by the explicit level-three
coordinate ring. -/
noncomputable def scheme : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)))

/-- The universal Weierstrass equation over the explicit fine-level ring. -/
def universalCurve : WeierstrassCurve CoordinateRing :=
  ⟨a1, 0, a3, 0, 0⟩

/-- Discriminant formula for the universal level-three equation. -/
theorem universalCurve_delta :
    universalCurve.Δ = a3 ^ 3 * (a1 ^ 3 - 27 * a3) := by
  simp only [universalCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem a1_cube_sub_27_a3 : a1 ^ 3 - 27 * a3 = smoothFactor := by
  simp only [a1, a3, smoothFactor, smoothFactorBase, map_pow, map_sub,
    map_mul, map_ofNat]

theorem a1_formula : a1 = 3 * c - 1 := by
  simp only [a1, a1Base, c, map_sub, map_mul, map_ofNat, map_one]

theorem a3_formula : a3 = -3 * c ^ 2 - b - 3 * b * c := by
  simp only [a3, a3Base, b, c, map_sub, map_neg, map_mul, map_pow,
    map_ofNat]

theorem a3_isUnit : IsUnit a3 := by
  change IsUnit (algebraMap AffineRing CoordinateRing a3Base)
  apply IsLocalization.Away.isUnit_of_dvd denominatorBase
  refine ⟨cBase * smoothFactorBase, ?_⟩
  simp only [denominatorBase]
  ring

theorem smoothFactor_isUnit : IsUnit smoothFactor := by
  change IsUnit (algebraMap AffineRing CoordinateRing smoothFactorBase)
  apply IsLocalization.Away.isUnit_of_dvd denominatorBase
  refine ⟨cBase * a3Base, ?_⟩
  simp only [denominatorBase]
  ring

theorem c_isUnit : IsUnit c := by
  change IsUnit (algebraMap AffineRing CoordinateRing cBase)
  apply IsLocalization.Away.isUnit_of_dvd denominatorBase
  refine ⟨a3Base * smoothFactorBase, ?_⟩
  simp only [denominatorBase]
  ring

/-! ## Non-vacuity of the explicit coordinate ring -/

/-- The `B`-coordinate of a concrete complex point of the affine relation. -/
def complexBValue : ℂ :=
  -(1 : ℂ) / 2 + ((Real.sqrt 3 : ℝ) : ℂ) / 6 * Complex.I

theorem complexBValue_quadratic :
    3 * complexBValue ^ 2 + 3 * complexBValue + 1 = 0 := by
  have hsqrt : (Real.sqrt 3) ^ 2 = (3 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [complexBValue, pow_two] <;> nlinarith

noncomputable def polynomialEval : PolynomialRing →ₐ[ℚ] ℂ :=
  MvPolynomial.aeval fun i => if i = 0 then complexBValue else 1

theorem polynomialEval_levelRelation : polynomialEval levelRelation = 0 := by
  simp only [polynomialEval, levelRelation, bPolynomial, cPolynomial,
    map_sub, map_pow, map_add, MvPolynomial.aeval_X, if_pos, if_neg
      (by decide : (1 : Fin 2) ≠ 0)]
  linear_combination -complexBValue_quadratic

noncomputable def affineEval : AffineRing →ₐ[ℚ] ℂ :=
  Ideal.Quotient.liftₐ levelIdeal polynomialEval (by
    intro f hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    simp [polynomialEval_levelRelation])

@[simp] theorem affineEval_bBase : affineEval bBase = complexBValue := by
  simp [affineEval, bBase, polynomialEval, bPolynomial]

@[simp] theorem affineEval_cBase : affineEval cBase = 1 := by
  simp [affineEval, cBase, polynomialEval, cPolynomial]

theorem affineEval_a3Base_ne_zero : affineEval a3Base ≠ 0 := by
  simp only [a3Base, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    affineEval_bBase, affineEval_cBase]
  intro h
  have hre := congrArg Complex.re h
  norm_num [complexBValue] at hre

theorem affineEval_smoothFactorBase_ne_zero :
    affineEval smoothFactorBase ≠ 0 := by
  simp only [smoothFactorBase, map_sub, map_pow, map_mul, a1Base,
    a3Base, map_neg, map_ofNat, map_one, affineEval_bBase,
    affineEval_cBase]
  intro h
  have hre := congrArg Complex.re h
  norm_num [complexBValue] at hre

theorem affineEval_denominatorBase_ne_zero :
    affineEval denominatorBase ≠ 0 := by
  rw [denominatorBase, map_mul, map_mul]
  exact mul_ne_zero (mul_ne_zero (by simp) affineEval_a3Base_ne_zero)
    affineEval_smoothFactorBase_ne_zero

theorem affineEval_denominatorBase_isUnit :
    IsUnit (affineEval denominatorBase) :=
  (affineEval_denominatorBase_ne_zero).isUnit

noncomputable def coordinateEval : CoordinateRing →+* ℂ :=
  IsLocalization.Away.lift denominatorBase affineEval_denominatorBase_isUnit

/-- The explicit fine-level coordinate ring is nonzero. -/
noncomputable instance coordinateRing_nontrivial : Nontrivial CoordinateRing :=
  ⟨⟨0, 1, by
      intro h
      have himage := congrArg coordinateEval h
      exact (zero_ne_one : (0 : ℂ) ≠ 1)
        ((map_zero coordinateEval).symm.trans
          (himage.trans (map_one coordinateEval)))⟩⟩

/-- The universal family is an actual elliptic Weierstrass curve. -/
theorem universalCurve_isElliptic : universalCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, universalCurve_delta,
    a1_cube_sub_27_a3]
  exact (a3_isUnit.pow 3).mul smoothFactor_isUnit

def firstLevelPoint : CoordinateRing × CoordinateRing := (0, 0)
def secondLevelPoint : CoordinateRing × CoordinateRing := (c, b + c)

/-- The first universal level-three section is the affine origin `(0,0)`. -/
theorem firstLevelPoint_onCurve :
    universalCurve.toAffine.Equation firstLevelPoint.1 firstLevelPoint.2 := by
  change universalCurve.toAffine.Equation 0 0
  rw [WeierstrassCurve.Affine.equation_zero]
  rfl

/-- The second universal level-three section has coordinates `(C,B+C)`. -/
theorem secondLevelPoint_onCurve :
    universalCurve.toAffine.Equation secondLevelPoint.1 secondLevelPoint.2 := by
  change universalCurve.toAffine.Equation c (b + c)
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [universalCurve, zero_mul, add_zero]
  rw [a1_formula, a3_formula]
  linear_combination coordinate_relation

/-- The first universal section lies on the three-division polynomial. -/
theorem firstLevelPoint_psiThree :
    universalCurve.Ψ₃.eval firstLevelPoint.1 = 0 := by
  change universalCurve.Ψ₃.eval 0 = 0
  simp [WeierstrassCurve.Ψ₃, universalCurve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- The second universal section also lies on the three-division polynomial. -/
theorem secondLevelPoint_psiThree :
    universalCurve.Ψ₃.eval secondLevelPoint.1 = 0 := by
  change universalCurve.Ψ₃.eval c = 0
  simp only [WeierstrassCurve.Ψ₃, universalCurve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, zero_mul,
    add_zero, mul_zero, zero_add]
  rw [a1_formula, a3_formula]
  linear_combination -(1 + 3 * c) ^ 2 * coordinate_relation

/-- The two universal three-division sections are distinct. -/
theorem levelPoints_ne : firstLevelPoint ≠ secondLevelPoint := by
  intro h
  have hx := congrArg Prod.fst h
  change (0 : CoordinateRing) = c at hx
  exact c_isUnit.ne_zero hx.symm

end
end StandardModularFineLevelThreeScheme
end VasiuICM
