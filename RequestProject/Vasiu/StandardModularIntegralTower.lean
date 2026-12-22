import RequestProject.Vasiu.StandardModularIntegralLevelTwentySeven
import RequestProject.Vasiu.UniformTrisectionTower

/-!
# The tower `Y(3ⁿ⁺²) → … → Y(9)` over the integral level-three model

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  `levelNineTower R` is the level-nine basis
`(P₉, Q₉)` over `Y(9)` in the uniform scaling `λ = 3/(3c − ω)`, as a
`UniformTrisection.TowerLevel`; `tower R n = (levelNineTower R).iterate n` is `Y(3ⁿ⁺²)`.

* Each step `tower R n → tower R (n + 1)` is finite, free, étale and surjective on spectra
  (`TowerLevel.next_*`).
* `tower_indep`: at every field point of `Y(3ⁿ⁺²)` the marked basis is independent of order
  `3ⁿ⁺²` (from `fibre_levelNine` at the base and `TowerLevel.indep_iterate`).
* The marked coordinates stay units at every level (fields `uP`, `uQ`, `dP`, `dQ`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM
namespace StandardModularLevelNine

open KummerNormalForm StandardModularIntegralLevelThree UniformTrisection TripleFormula
open WeierstrassCurve WeierstrassCurve.Affine

section Transport

variable {F : Type} [Field F] [DecidableEq F] (p : FieldParams F)

/-- Transport of order-nine independence to an equal curve and equal coordinates. -/
theorem indep_transport {a1 a3 x y x' y' x0 y0 x0' y0' : F} (ha1 : a1 = p.a1) (ha3 : a3 = p.a3)
    (hx : x = x0) (hy : y = y0) (hx' : x' = x0') (hy' : y' = y0')
    (hP0 : p.curve.toAffine.Nonsingular x0 y0) (hQ0 : p.curve.toAffine.Nonsingular x0' y0')
    (h9 : ∀ m n : ℤ, m • Point.some _ _ hP0 + n • Point.some _ _ hQ0 = 0 → (9 : ℤ) ∣ m ∧ (9 : ℤ) ∣ n)
    (hP : (W a1 a3).toAffine.Nonsingular x y) (hQ : (W a1 a3).toAffine.Nonsingular x' y') :
    IndepOfOrder (3 ^ (1 + 1)) (Point.some _ _ hP) (Point.some _ _ hQ) := by
  subst ha1 ha3 hx hy hx' hy'
  intro m n h
  have := h9 m n h
  norm_num; exact this

/-- The `D`-value of a point in two scalings. -/
theorem D_transport {a1 a3 x y : F} (ha1 : a1 = p.a1) (ha3 : a3 = p.a3)
    (h : 2 * y + p.a1 * x + p.a3 ≠ 0) : 2 * y + a1 * x + a3 ≠ 0 := by
  subst ha1 ha3; exact h

end Transport

section Base

variable (R : Type) [CommRing R]

local notation "A" => CoordinateRing R
local notation "L9" => LevelNine R
local notation "ι" => algebraMap A (LevelNine R)

theorem lamU_a1 : lamU R * ι (a1Coord R) = 3 * alN R := by
  simp only [lamU, alN, map_mul]; ring

theorem xP9_eq {F : Type} [Field F] (φ : L9 →+* F) :
    φ (XRP R) / φ (lamU R) ^ 2 = φ (xP9 R) := by
  have := ((lamU_isUnit R).map φ).ne_zero
  rw [XRP, map_mul, map_pow]; field_simp
theorem yP9_eq {F : Type} [Field F] (φ : L9 →+* F) :
    φ (YRP R) / φ (lamU R) ^ 3 = φ (yP9 R) := by
  have := ((lamU_isUnit R).map φ).ne_zero
  rw [YRP, map_mul, map_pow]; field_simp
theorem xQ9_eq {F : Type} [Field F] (φ : L9 →+* F) :
    φ (XRQ R) / φ (lamU R) ^ 2 = φ (xQ9 R) := by
  have := ((lamU_isUnit R).map φ).ne_zero
  rw [XRQ, map_mul, map_pow]; field_simp
theorem yQ9_eq {F : Type} [Field F] (φ : L9 →+* F) :
    φ (YRQ R) / φ (lamU R) ^ 3 = φ (yQ9 R) := by
  have := ((lamU_isUnit R).map φ).ne_zero
  rw [YRQ, map_mul, map_pow]; field_simp

theorem dP9_isUnit :
    IsUnit (2 * YRP R + 3 * alN R * XRP R + (alN R ^ 3 - 1)) := by
  refine UniformTrisection.isUnit_of_fibres' _ fun F _ _ φ => ?_
  obtain ⟨-, -, -, -, -, e⟩ := field_data φ (XR := XRP R) (YR := YRP R) (three_isUnit9 R)
    (lamU_isUnit R) (lamU_a1 R) (lamU_a3 R) (alN_cube_sub_one_isUnit R)
  rw [← e, xP9_eq, yP9_eq, map_xP9, map_yP9]
  refine mul_ne_zero ?_ (pow_ne_zero 3 ((lamU_isUnit R).map φ).ne_zero)
  exact D_transport _ ((fieldParams_a1 (φ.comp ι)).symm) ((fieldParams_a3 (φ.comp ι)).symm)
    (D_P9 (R := R) φ)

theorem dQ9_isUnit :
    IsUnit (2 * YRQ R + 3 * alN R * XRQ R + (alN R ^ 3 - 1)) := by
  refine UniformTrisection.isUnit_of_fibres' _ fun F _ _ φ => ?_
  obtain ⟨-, -, -, -, -, e⟩ := field_data φ (XR := XRQ R) (YR := YRQ R) (three_isUnit9 R)
    (lamU_isUnit R) (lamU_a1 R) (lamU_a3 R) (alN_cube_sub_one_isUnit R)
  rw [← e, xQ9_eq, yQ9_eq, map_xQ9, map_yQ9]
  refine mul_ne_zero ?_ (pow_ne_zero 3 ((lamU_isUnit R).map φ).ne_zero)
  exact D_transport _ ((fieldParams_a1 (φ.comp ι)).symm) ((fieldParams_a3 (φ.comp ι)).symm)
    (D_Q9 (R := R) φ)

/-- **The level-nine base of the tower.** -/
def levelNineTower : TowerLevel where
  S := L9
  lam := lamU R
  a1 := ι (a1Coord R)
  a3 := ι (a3Coord R)
  al := alN R
  w := wN R
  XP := XRP R
  YP := YRP R
  XQ := XRQ R
  YQ := YRQ R
  hlam := lamU_isUnit R
  hA1 := lamU_a1 R
  hA3 := lamU_a3 R
  h3 := three_isUnit9 R
  hw := wN_rel R
  hA := alN_cube_sub_one_isUnit R
  eqP := scaled_eq R (eqP9 R)
  eqQ := scaled_eq R (eqQ9 R)
  uP := YRP_isUnit R
  uQ := YRQ_isUnit R
  dP := dP9_isUnit R
  dQ := dQ9_isUnit R

/-- The base basis is independent of order `9` at every field point. -/
theorem levelNineTower_indep : (levelNineTower R).Indep (1 + 1) := by
  intro F _ _ φ hP hQ
  exact indep_transport (fieldParams R (φ.comp ι)) ((fieldParams_a1 (φ.comp ι)).symm)
    ((fieldParams_a3 (φ.comp ι)).symm) ((xP9_eq R φ).trans (map_xP9 φ))
    ((yP9_eq R φ).trans (map_yP9 φ)) ((xQ9_eq R φ).trans (map_xQ9 φ))
    ((yQ9_eq R φ).trans (map_yQ9 φ)) (rootsP R φ).nonsingular (rootsQ R φ).nonsingular
    (fibre_levelNine R φ).2.2 hP hQ

/-- **`Y(3ⁿ⁺²)`**: `n` uniform trisection steps above `Y(9)`. -/
def tower (n : ℕ) : TowerLevel := (levelNineTower R).iterate n

/-- **Fibrewise modular interpretation at every level**: at every field point of `Y(3ⁿ⁺²)`, the
marked basis is independent of order `3ⁿ⁺²`. -/
theorem tower_indep (n : ℕ) : (tower R n).Indep (1 + 1 + n) :=
  (levelNineTower R).indep_iterate (levelNineTower_indep R) n

end Base

end StandardModularLevelNine
end VasiuICM
