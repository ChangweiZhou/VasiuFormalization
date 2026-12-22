import RequestProject.Vasiu.StandardModularIntegralLevelThreeAlgebra

/-!
# The universal elliptic curve over the integral level-three model

Iteration 2, track B, first step of the end-to-end `Y(9) → Y(3)` artifact
(`docs/ITERATION_02_LOG.md`).

`StandardModularFineLevelThreeScheme` proves over `ℚ` that the universal Weierstrass curve
`y² + a₁xy + a₃y = x³` on the level-three coordinate ring is elliptic and carries two
three-division sections.  `StandardModularIntegralLevelThreeAlgebra` rebuilt only the coordinate
ring over an arbitrary base `R`.  This module rebuilds the **family** over every base `R`:

* `universalCurve R` over `CoordinateRing R`, with `universalCurve_isElliptic` (its discriminant
  `a₃³(a₁³ − 27a₃)` is a unit because both factors divide the inverted denominator);
* the sections `(0,0)` and `(C, B+C)` on it, both on the three-division polynomial `Ψ₃`;
* compatibility with change of base ring (`map_universalCurve`).

Not claimed: the fine-moduli universal property of this family for arbitrary base schemes.
-/

noncomputable section

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM
namespace StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- `B` in the coordinate ring. -/
def bCoord : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (bBase R)
/-- `C` in the coordinate ring. -/
def cCoord : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (cBase R)
/-- `a₁` in the coordinate ring. -/
def a1Coord : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (a1Base R)
/-- `a₃` in the coordinate ring. -/
def a3Coord : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (a3Base R)

theorem base_relation_R : bBase R ^ 3 = (bBase R + cBase R) ^ 3 := by
  have h := levelRelation_mk_zero R
  simp only [levelRelation, map_sub, map_pow, map_add] at h
  exact sub_eq_zero.mp h

theorem coord_relation : bCoord R ^ 3 = (bCoord R + cCoord R) ^ 3 := by
  have h := congrArg (algebraMap (AffineRing R) (CoordinateRing R)) (base_relation_R R)
  simpa only [bCoord, cCoord, map_pow, map_add] using! h

theorem a1Coord_formula : a1Coord R = 3 * cCoord R - 1 := by
  simp only [a1Coord, a1Base, cCoord, map_sub, map_mul, map_ofNat, map_one]

theorem a3Coord_formula : a3Coord R = -3 * cCoord R ^ 2 - bCoord R - 3 * bCoord R * cCoord R := by
  simp only [a3Coord, a3Base, bCoord, cCoord, map_sub, map_mul, map_neg, map_pow, map_ofNat]

theorem denominator_isUnit :
    IsUnit (algebraMap (AffineRing R) (CoordinateRing R) (denominatorBase R)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem a3Coord_isUnit : IsUnit (a3Coord R) := by
  have h := denominator_isUnit R
  simp only [denominatorBase, map_mul] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)

theorem smoothFactor_isUnit : IsUnit (a1Coord R ^ 3 - 27 * a3Coord R) := by
  have h := denominator_isUnit R
  simp only [denominatorBase, map_mul] at h
  have := isUnit_of_mul_isUnit_right h
  simpa only [smoothFactorBase, a1Coord, a3Coord, map_sub, map_pow, map_mul, map_ofNat]
    using this

/-- **The universal Weierstrass curve over the integral level-three coordinate ring.** -/
def universalCurve : WeierstrassCurve (CoordinateRing R) := ⟨a1Coord R, 0, a3Coord R, 0, 0⟩

theorem universalCurve_delta :
    (universalCurve R).Δ = a3Coord R ^ 3 * (a1Coord R ^ 3 - 27 * a3Coord R) := by
  simp only [universalCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- **The universal family is elliptic over every base.** -/
theorem universalCurve_isElliptic : (universalCurve R).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, universalCurve_delta]
  exact ((a3Coord_isUnit R).pow 3).mul (smoothFactor_isUnit R)

/-- The first level-three section `(0,0)` lies on the curve. -/
theorem firstLevelPoint_onCurve : (universalCurve R).toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_zero]
  rfl

/-- The second level-three section `(C, B+C)` lies on the curve. -/
theorem secondLevelPoint_onCurve :
    (universalCurve R).toAffine.Equation (cCoord R) (bCoord R + cCoord R) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [universalCurve, zero_mul, add_zero]
  rw [a1Coord_formula, a3Coord_formula]
  linear_combination coord_relation R

/-- The first section lies on the three-division polynomial. -/
theorem firstLevelPoint_psiThree : (universalCurve R).Ψ₃.eval 0 = 0 := by
  simp [WeierstrassCurve.Ψ₃, universalCurve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- The second section lies on the three-division polynomial. -/
theorem secondLevelPoint_psiThree : (universalCurve R).Ψ₃.eval (cCoord R) = 0 := by
  simp only [WeierstrassCurve.Ψ₃, universalCurve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, zero_mul,
    add_zero, mul_zero, zero_add]
  rw [a1Coord_formula, a3Coord_formula]
  linear_combination -(1 + 3 * cCoord R) ^ 2 * coord_relation R

section BaseChange

variable (K : Type) [CommRing K] [Algebra R K]

theorem coordMap_aff (x : AffineRing R) :
    coordMap R K (algebraMap (AffineRing R) (CoordinateRing R) x) =
      algebraMap (AffineRing K) (CoordinateRing K) (affMap R K x) := by
  rw [← RingHom.comp_apply, coordMap_comp, RingHom.comp_apply]

/-- **The universal family commutes with change of base ring.** -/
theorem map_universalCurve :
    (universalCurve R).map (coordMap R K) = universalCurve K := by
  have ha1 : coordMap R K (a1Coord R) = a1Coord K := by
    rw [a1Coord_formula, a1Coord_formula, map_sub, map_mul, map_ofNat, map_one, cCoord,
      coordMap_aff, affMap_cBase, ← cCoord]
  have ha3 : coordMap R K (a3Coord R) = a3Coord K := by
    rw [a3Coord_formula, a3Coord_formula]
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat, cCoord, bCoord, coordMap_aff,
      affMap_bBase, affMap_cBase]
  ext <;> simp [universalCurve, ha1, ha3]

end BaseChange

end StandardModularIntegralLevelThree
end VasiuICM

#print axioms VasiuICM.StandardModularIntegralLevelThree.universalCurve_isElliptic
#print axioms VasiuICM.StandardModularIntegralLevelThree.map_universalCurve
