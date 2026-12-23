import RequestProject.Vasiu.StandardModularIntegralLevelNine
import RequestProject.Vasiu.UniformTrisectionStep
import RequestProject.Foundations.IndependenceLift

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# `Y(27) → Y(9)` by the uniform trisection step

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  The level-nine points `P₉`, `Q₉` of
`StandardModularIntegralLevelNine` are trisected by the **level-independent** algebra of
`UniformTrisectionStep` (no level-specific Kummer formulas): with `f = 3c - ω`, `λ = 3/f`,
`α = a₁/f`,

`Y(27) = Tri(Q₉) over Tri(P₉) over Y(9)`.

* `levelTwentySeven_etale`, `…_finite`, `…_comap_surjective`: finite étale and surjective over
  `Y(9)` (hence over `Y(3)`).
* `fibre_levelTwentySeven`: at every field-valued point, points `P₂₇`, `Q₂₇` with
  `3P₂₇ = P₉`, `3Q₂₇ = Q₉`, independent of order `27` — the **fibrewise modular
  interpretation** at level `27` (via `fibre_data` and `UniformTrisection.fibre_trisect2`).

The unit hypotheses of the step (`y(P₉)`, `y(Q₉)` invertible) are proved fibrewise: at a field
point, `y = 0` forces the point to be `(0, 0)`, which is `3`-torsion, contradicting `3P₉ = T ≠ 0`.
Not claimed: that every level-27 structure is realised (the analogue of `every_lift_realised`).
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

/-! ## Field-level facts about points of exact order nine -/

section FieldFacts

variable {F : Type} [Field F] [DecidableEq F] (p : FieldParams F)

/-- A point with `3P = T` is not `(0, 0)`, so its `y`-coordinate is nonzero. -/
theorem y_ne_zero_of_three {x y : F} (h : p.curve.toAffine.Nonsingular x y)
    (h3 : (3 : ℕ) • Point.some _ _ h ≠ 0) : y ≠ 0 := by
  intro hy0
  subst hy0
  have e := h.left
  rw [equation_iff] at e
  simp only [FieldParams.curve_a₁, FieldParams.curve_a₂, FieldParams.curve_a₃,
    FieldParams.curve_a₄, FieldParams.curve_a₆] at e
  have hx : x = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination -e)
  subst hx
  have hT : Point.some _ _ h = p.T := rfl
  rw [hT] at h3
  exact h3 p.T_three

/-- A point of exact order nine (in the sense of independence) is not `2`-torsion. -/
theorem D_ne_zero_of_indep {x y : F} (h : p.curve.toAffine.Nonsingular x y)
    (h9 : ∀ m : ℤ, m • Point.some _ _ h = 0 → (9 : ℤ) ∣ m) : 2 * y + p.a1 * x + p.a3 ≠ 0 := by
  intro hD
  have hy : p.curve.toAffine.negY x y = y := by
    simp only [negY, FieldParams.curve_a₁, FieldParams.curve_a₃]; linear_combination -hD
  have hneg : -Point.some _ _ h = Point.some _ _ h := by
    rw [Point.neg_some]; exact FieldParams.some_eq_some p _ _ rfl hy
  have h2 : (2 : ℤ) • Point.some _ _ h = 0 := by
    rw [two_zsmul]; nth_rewrite 2 [← hneg]; exact add_neg_cancel _
  have := h9 2 h2
  norm_num at this

/-- Generic final step: trisections of an order-nine basis are a level-27 basis. -/
theorem levelTwentySeven_of_trisect {xP yP xQ yQ : F}
    (hP : p.curve.toAffine.Nonsingular xP yP) (hQ : p.curve.toAffine.Nonsingular xQ yQ)
    (h9 : ∀ m n : ℤ, m • Point.some _ _ hP + n • Point.some _ _ hQ = 0 → (9 : ℤ) ∣ m ∧ (9 : ℤ) ∣ n)
    (P' Q' : (TripleFormula.W p.a1 p.a3).toAffine.Point) (eP : 3 • P' = Point.some _ _ hP)
    (eQ : 3 • Q' = Point.some _ _ hQ) :
    ∃ P Q : p.curve.toAffine.Point, (3 : ℕ) • P = Point.some _ _ hP ∧
      (3 : ℕ) • Q = Point.some _ _ hQ ∧ IndepOfOrder 27 P Q := by
  refine ⟨P', Q', eP, eQ, ?_⟩
  have hi : IndepOfOrder (3 ^ (1 + 1)) (Point.some _ _ hP) (Point.some _ _ hQ) := fun m n h => by
    have := h9 m n h
    norm_num; exact this
  have := IndepOfOrder.lift hi
    (by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]; exact eP)
    (by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]; exact eQ)
  norm_num at this
  exact this

end FieldFacts

/-! ## The uniform scaling over `Y(9)` -/

section Ring

variable (R : Type) [CommRing R]

local notation "A" => CoordinateRing R
local notation "c" => cCoord R
local notation "L9" => LevelNine R
local notation "ι" => algebraMap A (LevelNine R)

/-- `f⁻¹`, `f = 3c - ω` (`f³ = a₁³ - 27a₃`). -/
def fInv : A := ↑(f_isUnit R).unit⁻¹

theorem f_mul_fInv : (3 * c - w R) * fInv R = 1 := (f_isUnit R).mul_val_inv

/-- The uniform scaling `λ = 3/f`. -/
def lamU : L9 := 3 * ι (fInv R)
/-- `α = a₁/f`. -/
def alN : L9 := ι (a1Coord R * fInv R)
/-- `ω` over `Y(9)`. -/
def wN : L9 := ι (w R)

theorem wN_rel : wN R ^ 2 + wN R + 1 = 0 := by
  rw [wN, ← map_pow, ← map_one ι, ← map_add, ← map_add, hw, map_zero]

theorem three_isUnit9 : IsUnit (3 : L9) := three_isUnit_map R

theorem lamU_isUnit : IsUnit (lamU R) :=
  (three_isUnit9 R).mul (((f_isUnit R).unit⁻¹.isUnit).map ι)

theorem lamU_a3 : lamU R ^ 3 * ι (a3Coord R) = alN R ^ 3 - 1 := by
  have h1 := congrArg ι (smooth_eq R)
  have h2 := congrArg ι (f_mul_fInv R)
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_one] at h1 h2
  simp only [lamU, alN, map_mul]
  linear_combination (-ι (fInv R) ^ 3) * h1 -
    (((3 * ι c - ι (w R)) * ι (fInv R)) ^ 2 + (3 * ι c - ι (w R)) * ι (fInv R) + 1) * h2

theorem alN_cube_sub_one_isUnit : IsUnit (alN R ^ 3 - 1) := by
  rw [← lamU_a3]
  refine ((lamU_isUnit R).pow 3).mul ?_
  refine IsUnit.map ι (isUnit_of_mul_isUnit_left (y := w R - 1) ?_)
  rw [a3_mul_w_sub_one]
  exact (((c_isUnit R).mul (w_isUnit R)).mul (e_isUnit R)).neg

/-- The scaled equation `Y² + 3αXY + (α³ - 1)Y = X³` for `X = λ²x`, `Y = λ³y`. -/
theorem scaled_eq {x y : L9}
    (h : y ^ 2 + ι (a1Coord R) * x * y + ι (a3Coord R) * y = x ^ 3) :
    (lamU R ^ 3 * y) ^ 2 + 3 * alN R * (lamU R ^ 2 * x) * (lamU R ^ 3 * y) +
      (alN R ^ 3 - 1) * (lamU R ^ 3 * y) = (lamU R ^ 2 * x) ^ 3 := by
  rw [← lamU_a3]
  have e : 3 * alN R = lamU R * ι (a1Coord R) := by
    simp only [lamU, alN, map_mul]; ring
  rw [e]; linear_combination lamU R ^ 6 * h

/-- `x(P₉)`, `y(P₉)`, `x(Q₉)`, `y(Q₉)` in `Y(9)` (actual coordinates). -/
def xP9 : L9 := inclP R (XP.eval (algebraMap A (LP R) (w R)) (algebraMap A (LP R) c) (uP R) (vP R) *
  algebraMap A (LP R) (lamInv R) ^ 2)
def yP9 : L9 := inclP R (YP.eval (algebraMap A (LP R) (w R)) (algebraMap A (LP R) c) (uP R) (vP R) *
  algebraMap A (LP R) (lamInv R) ^ 3)
def xQ9 : L9 := inclQ R (XQ.eval (algebraMap A (LQ R) (w R)) (algebraMap A (LQ R) c) (uQ R) (vQ R) *
  algebraMap A (LQ R) (lamInv R) ^ 2)
def yQ9 : L9 := inclQ R (YQ.eval (algebraMap A (LQ R) (w R)) (algebraMap A (LQ R) c) (uQ R) (vQ R) *
  algebraMap A (LQ R) (lamInv R) ^ 3)

theorem eqP9 : yP9 R ^ 2 + ι (a1Coord R) * xP9 R * yP9 R + ι (a3Coord R) * yP9 R = xP9 R ^ 3 := by
  have h := markingP_onCurve R
  rw [equation_iff] at h
  simp only [curveOver, universalCurve, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero] at h
  have h' := congrArg (inclP R) h
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero] at h'
  simp only [xP9, yP9, map_mul, map_pow, AlgHom.commutes]
  linear_combination h'

theorem eqQ9 : yQ9 R ^ 2 + ι (a1Coord R) * xQ9 R * yQ9 R + ι (a3Coord R) * yQ9 R = xQ9 R ^ 3 := by
  have h := markingQ_onCurve R
  rw [equation_iff] at h
  simp only [curveOver, universalCurve, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero] at h
  have h' := congrArg (inclQ R) h
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero] at h'
  simp only [xQ9, yQ9, map_mul, map_pow, AlgHom.commutes]
  linear_combination h'

/-- An element nonvanishing at every field-valued point is a unit. -/
theorem isUnit_of_fibres {B : Type} [CommRing B] (x : B)
    (h : ∀ (F : Type) [Field F] [DecidableEq F] (ψ : B →+* F), ψ x ≠ 0) : IsUnit x := by
  by_contra hx
  obtain ⟨M, hM, hxM⟩ := exists_max_ideal_of_mem_nonunits hx
  haveI : M.IsMaximal := hM
  letI : Field (B ⧸ M) := Ideal.Quotient.field M
  classical
  exact h (B ⧸ M) (Ideal.Quotient.mk M) (Ideal.Quotient.eq_zero_iff_mem.mpr hxM)


end Ring

section FibreValues

variable {R : Type} [CommRing R]

local notation "A" => CoordinateRing R
local notation "c" => cCoord R
local notation "ι" => algebraMap A (LevelNine R)


theorem map_lamInv {F : Type} [Field F] [DecidableEq F]
    (ψ : LevelNine R →+* F) : ψ (ι (lamInv R)) = (fieldParams R (F := F) (ψ.comp ι)).lam⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h := congrArg ψ (congrArg ι (lam_mul_lamInv R))
  simp only [map_mul, map_add, map_pow, map_ofNat, map_one] at h
  simpa [FieldParams.lam, fieldParams] using! h

theorem map_xP9 {F : Type} [Field F] [DecidableEq F]
    (ψ : LevelNine R →+* F) : ψ (xP9 R) = (rootsP R ψ).X / (fieldParams R (F := F) (ψ.comp ι)).lam ^ 2 := by
  have e := KV.eval_map (ψ.comp (inclP R).toRingHom) (algebraMap A (LP R) (w R))
    (algebraMap A (LP R) c) (uP R) (vP R) XP
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at e
  simp only [xP9, map_mul, map_pow, AlgHom.commutes, e, map_lamInv, div_eq_mul_inv, inv_pow]
  congr 1

theorem map_yP9 {F : Type} [Field F] [DecidableEq F]
    (ψ : LevelNine R →+* F) : ψ (yP9 R) = (rootsP R ψ).Y / (fieldParams R (F := F) (ψ.comp ι)).lam ^ 3 := by
  have e := KV.eval_map (ψ.comp (inclP R).toRingHom) (algebraMap A (LP R) (w R))
    (algebraMap A (LP R) c) (uP R) (vP R) YP
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at e
  simp only [yP9, map_mul, map_pow, AlgHom.commutes, e, map_lamInv, div_eq_mul_inv, inv_pow]
  congr 1

theorem map_xQ9 {F : Type} [Field F] [DecidableEq F]
    (ψ : LevelNine R →+* F) : ψ (xQ9 R) = (rootsQ R ψ).X / (fieldParams R (F := F) (ψ.comp ι)).lam ^ 2 := by
  have e := KV.eval_map (ψ.comp (inclQ R).toRingHom) (algebraMap A (LQ R) (w R))
    (algebraMap A (LQ R) c) (uQ R) (vQ R) XQ
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at e
  simp only [xQ9, map_mul, map_pow, AlgHom.commutes, e, map_lamInv, div_eq_mul_inv, inv_pow]
  congr 1

theorem map_yQ9 {F : Type} [Field F] [DecidableEq F]
    (ψ : LevelNine R →+* F) : ψ (yQ9 R) = (rootsQ R ψ).Y / (fieldParams R (F := F) (ψ.comp ι)).lam ^ 3 := by
  have e := KV.eval_map (ψ.comp (inclQ R).toRingHom) (algebraMap A (LQ R) (w R))
    (algebraMap A (LQ R) c) (uQ R) (vQ R) YQ
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at e
  simp only [yQ9, map_mul, map_pow, AlgHom.commutes, e, map_lamInv, div_eq_mul_inv, inv_pow]
  congr 1

end FibreValues

section Units

variable (R : Type) [CommRing R]

theorem yP9_isUnit : IsUnit (yP9 R) := isUnit_of_fibres _ fun F _ _ ψ => by
  rw [map_yP9]
  refine y_ne_zero_of_three _ (rootsP R ψ).nonsingular ?_
  show (3 : ℕ) • (rootsP R ψ).point ≠ 0
  rw [(rootsP R ψ).three_nsmul]; exact Point.some_ne_zero _

theorem yQ9_isUnit : IsUnit (yQ9 R) := isUnit_of_fibres _ fun F _ _ ψ => by
  rw [map_yQ9]
  refine y_ne_zero_of_three _ (rootsQ R ψ).nonsingular ?_
  show (3 : ℕ) • (rootsQ R ψ).point ≠ 0
  rw [(rootsQ R ψ).three_nsmul]; exact Point.some_ne_zero _

end Units

/-! ## The level-27 algebra -/

section Tower

variable (R : Type) [CommRing R]

local notation "A" => CoordinateRing R
local notation "L9" => LevelNine R
local notation "ι" => algebraMap A (LevelNine R)

/-- Scaled coordinates `X = λ²x`, `Y = λ³y` of `P₉`, `Q₉`. -/
def XRP : L9 := lamU R ^ 2 * xP9 R
def YRP : L9 := lamU R ^ 3 * yP9 R
def XRQ : L9 := lamU R ^ 2 * xQ9 R
def YRQ : L9 := lamU R ^ 3 * yQ9 R

theorem YRP_isUnit : IsUnit (YRP R) := ((lamU_isUnit R).pow 3).mul (yP9_isUnit R)
theorem YRQ_isUnit : IsUnit (YRQ R) := ((lamU_isUnit R).pow 3).mul (yQ9_isUnit R)

/-- **`Y(27)`**: trisect `P₉`, then `Q₉`, with the level-independent algebra. -/
abbrev LevelTwentySeven : Type :=
  Tri2 (alN R) (wN R) (XRP R) (YRP R) (XRQ R) (YRQ R) (YRP_isUnit R) (YRQ_isUnit R)

/-- **`Y(27) → Y(9)` is étale.** -/
theorem levelTwentySeven_etale : Algebra.Etale L9 (LevelTwentySeven R) :=
  tri2_etale (YRP_isUnit R) (YRQ_isUnit R) (three_isUnit9 R) (wN_rel R) (scaled_eq R (eqP9 R)) (scaled_eq R (eqQ9 R))

/-- **`Y(27) → Y(9)` is finite and free** (of rank `81`). -/
theorem levelTwentySeven_finite : Module.Finite L9 (LevelTwentySeven R) :=
  tri2_finite (YRP_isUnit R) (YRQ_isUnit R)

theorem levelTwentySeven_free : Module.Free L9 (LevelTwentySeven R) :=
  tri2_free (YRP_isUnit R) (YRQ_isUnit R)

/-- **`Y(27) → Y(9)` is surjective on spectra.** -/
theorem levelTwentySeven_comap_surjective :
    Function.Surjective (PrimeSpectrum.comap (algebraMap L9 (LevelTwentySeven R))) :=
  tri2_comap_surjective (YRP_isUnit R) (YRQ_isUnit R)

end Tower


/-! ## The fibres of `Y(27)` -/

section Fibre27

variable {R : Type} [CommRing R]

local notation "A" => CoordinateRing R
local notation "L9" => LevelNine R
local notation "ι" => algebraMap A (LevelNine R)

variable {F : Type} [Field F] [DecidableEq F]

theorem fieldParams_a1 (φ : A →+* F) : (fieldParams R φ).a1 = φ (a1Coord R) := by
  simp [FieldParams.a1, fieldParams, a1Coord_formula]
  left; exact (map_ofNat φ 3).symm

theorem fieldParams_a3 (φ : A →+* F) : (fieldParams R φ).a3 = φ (a3Coord R) := by
  have := congrArg WeierstrassCurve.a₃ (curve_map R φ)
  simp only [WeierstrassCurve.map_a₃, universalCurve, FieldParams.curve_a₃] at this
  exact this.symm

-- Mathlib v4.34: this proof needs the old project-wide transparency setting.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The field-level data of the uniform step at a point `ψ₉` of `Y(9)`. -/
theorem fibre_data (ψ9 : L9 →+* F) :
    ψ9 (lamU R) ≠ 0 ∧ (3 : F) ≠ 0 ∧
    ψ9 (lamU R) * (fieldParams R (ψ9.comp ι)).a1 = 3 * ψ9 (alN R) ∧
    ψ9 (lamU R) ^ 3 * (fieldParams R (ψ9.comp ι)).a3 = ψ9 (alN R) ^ 3 - 1 ∧
    ψ9 (alN R) ^ 3 - 1 ≠ 0 ∧
    ψ9 (XRP R) = ψ9 (lamU R) ^ 2 * ((rootsP R ψ9).X / (fieldParams R (ψ9.comp ι)).lam ^ 2) ∧
    ψ9 (YRP R) = ψ9 (lamU R) ^ 3 * ((rootsP R ψ9).Y / (fieldParams R (ψ9.comp ι)).lam ^ 3) ∧
    ψ9 (XRQ R) = ψ9 (lamU R) ^ 2 * ((rootsQ R ψ9).X / (fieldParams R (ψ9.comp ι)).lam ^ 2) ∧
    ψ9 (YRQ R) = ψ9 (lamU R) ^ 3 * ((rootsQ R ψ9).Y / (fieldParams R (ψ9.comp ι)).lam ^ 3) := by
  have hA3u := ((alN_cube_sub_one_isUnit R).map ψ9).ne_zero
  simp only [map_sub, map_pow, map_one] at hA3u
  have hA3 := congrArg ψ9 (lamU_a3 R)
  simp only [map_sub, map_pow, map_one, map_mul] at hA3
  refine ⟨((lamU_isUnit R).map ψ9).ne_zero, ?_, ?_, ?_, hA3u, ?_, ?_, ?_, ?_⟩
  · have := ((three_isUnit9 R).map ψ9).ne_zero
    rwa [map_ofNat] at this
  · rw [fieldParams_a1]
    simp only [lamU, alN, RingHom.comp_apply, map_mul, map_ofNat]; ring
  · rw [fieldParams_a3, RingHom.comp_apply]; exact hA3
  · show ψ9 (lamU R ^ _ * _) = _
    rw [map_mul, map_pow, map_xP9 (R := R) ψ9]
  · show ψ9 (lamU R ^ _ * _) = _
    rw [map_mul, map_pow, map_yP9 (R := R) ψ9]
  · show ψ9 (lamU R ^ _ * _) = _
    rw [map_mul, map_pow, map_xQ9 (R := R) ψ9]
  · show ψ9 (lamU R ^ _ * _) = _
    rw [map_mul, map_pow]
    congr 1
    exact map_yQ9 (R := R) ψ9

/-- `P₉` is not `2`-torsion at any field point of `Y(9)`. -/
theorem D_P9 (ψ9 : L9 →+* F) :
    2 * ((rootsP R ψ9).Y / (fieldParams R (ψ9.comp ι)).lam ^ 3) +
      (fieldParams R (ψ9.comp ι)).a1 * ((rootsP R ψ9).X / (fieldParams R (ψ9.comp ι)).lam ^ 2) +
      (fieldParams R (ψ9.comp ι)).a3 ≠ 0 :=
  D_ne_zero_of_indep _ (rootsP R ψ9).nonsingular fun m hm =>
    ((fibre_levelNine R ψ9).2.2 m 0 (by rw [zero_smul, add_zero]; exact hm)).1

/-- `Q₉` is not `2`-torsion at any field point of `Y(9)`. -/
theorem D_Q9 (ψ9 : L9 →+* F) :
    2 * ((rootsQ R ψ9).Y / (fieldParams R (ψ9.comp ι)).lam ^ 3) +
      (fieldParams R (ψ9.comp ι)).a1 * ((rootsQ R ψ9).X / (fieldParams R (ψ9.comp ι)).lam ^ 2) +
      (fieldParams R (ψ9.comp ι)).a3 ≠ 0 :=
  D_ne_zero_of_indep _ (rootsQ R ψ9).nonsingular fun n hn =>
    ((fibre_levelNine R ψ9).2.2 0 n (by rw [zero_smul, zero_add]; exact hn)).2

-- Mathlib v4.31: elaborating this application is slower.
set_option maxHeartbeats 4000000 in
/-- **Fibrewise modular interpretation at level 27.**  At every field-valued point `ψ` of
`Y(27)`, lying over the point `ψ₉` of `Y(9)`, there are points `P₂₇`, `Q₂₇` of the fibre curve
with `3P₂₇ = P₉`, `3Q₂₇ = Q₉`, independent of order `27`. -/
theorem fibre_levelTwentySeven (ψ : LevelTwentySeven R →+* F) :
    ∃ P Q : (fieldParams R ((ψ.comp (algebraMap L9 (LevelTwentySeven R))).comp ι)).curve.toAffine.Point,
      (3 : ℕ) • P = (rootsP R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).point ∧ (3 : ℕ) • Q = (rootsQ R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).point ∧
      IndepOfOrder 27 P Q := by
  obtain ⟨hl, h3, hA1, hA3, hA3u, hXP, hYP, hXQ, hYQ⟩ := fibre_data (R := R) (F := F) (ψ.comp (algebraMap L9 (LevelTwentySeven R)))
  have h9 := fibre_levelNine (F := F) R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))
  obtain ⟨P', Q', eP, eQ⟩ := @fibre_trisect2 (LevelNine R) _ (alN R) (wN R) (XRP R) (YRP R)
    (XRQ R) (YRQ R) (YRP_isUnit R) (YRQ_isUnit R) F _ _ ψ h3
    (fieldParams R ((ψ.comp (algebraMap L9 (LevelTwentySeven R))).comp ι)).a1 (fieldParams R ((ψ.comp (algebraMap L9 (LevelTwentySeven R))).comp ι)).a3 ((ψ.comp (algebraMap L9 (LevelTwentySeven R))) (lamU R))
    _ _ _ _ hl hA1 hA3 hA3u (wN_rel R) hXP hYP hXQ hYQ
    (rootsP R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).nonsingular (D_P9 (R := R) (F := F) (ψ.comp (algebraMap L9 (LevelTwentySeven R))))
    (rootsQ R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).nonsingular (D_Q9 (R := R) (F := F) (ψ.comp (algebraMap L9 (LevelTwentySeven R))))
  exact levelTwentySeven_of_trisect _ (rootsP R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).nonsingular (rootsQ R (ψ.comp (algebraMap L9 (LevelTwentySeven R)))).nonsingular
    h9.2.2 P' Q' eP eQ

end Fibre27

end StandardModularLevelNine
end VasiuICM
