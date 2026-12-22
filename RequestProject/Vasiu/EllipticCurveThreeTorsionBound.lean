import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card

/-!
# A cardinality bound for the three-torsion of a Weierstrass curve

This module proves, over an arbitrary field `F` in which `3 ≠ 0`, that the set
of points of a Weierstrass curve killed by `3` has at most **nine** elements:

`threeTorsion_ncard_le_nine :
  {P : W.Point | (3 : ℕ) • P = 0}.ncard ≤ 9`.

The bound is genuinely proved, not assumed.  The argument is the classical
one, carried out entirely with the affine group law:

* a nonzero point `P = (x, y)` with `3 • P = 0` satisfies `2P = -P`; it cannot
  be two-torsion, so the tangent slope `s` at `P` is defined and the doubling
  formula gives `addX x x s = x`;
* clearing the tangent denominator `d = 2y + a₁x + a₃` turns that into the
  polynomial identity
  `n² + a₁ n d - (a₂ + 3x) d² = -Ψ₃(x)` modulo the Weierstrass equation,
  where `n = 3x² + 2a₂x + a₄ - a₁y`, so `x` is a root of the three-division
  polynomial `Ψ₃` (`psiThree_eval_eq_zero_of_three_nsmul_eq_zero`);
* `Ψ₃` has degree at most four and leading coefficient `3`, hence is nonzero
  and has at most four roots;
* for each such `x`, the `Y`-coordinate is a root of the monic quadratic
  `Y² + (a₁x + a₃)Y - (x³ + a₂x² + a₄x + a₆)`, so at most two values occur;
* therefore at most `4 · 2 = 8` nonzero points, plus the point at infinity.

Nothing here is specific to any particular curve or level structure; the
statement is about an arbitrary `WeierstrassCurve.Affine F`.
-/

namespace VasiuICM
namespace EllipticCurveThreeTorsion

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-! ## The three-division polynomial -/

/-- The three-division polynomial written with all coefficients in `C`-form. -/
theorem psiThree_eq :
    W.Ψ₃ = C 3 * X ^ 4 + C W.b₂ * X ^ 3 + C (3 * W.b₄) * X ^ 2
      + C (3 * W.b₆) * X + C W.b₈ := by
  have h3 : (3 : F[X]) = C 3 := (C_ofNat 3).symm
  rw [WeierstrassCurve.Ψ₃, h3, C_mul, C_mul]

/-- The leading coefficient of the three-division polynomial is `3`. -/
theorem psiThree_coeff_four : W.Ψ₃.coeff 4 = 3 := by
  rw [psiThree_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, if_true,
    mul_one, mul_zero, mul_ite]
  norm_num

/-- Away from characteristic three the three-division polynomial is nonzero. -/
theorem psiThree_ne_zero (h3 : (3 : F) ≠ 0) : W.Ψ₃ ≠ 0 := fun h =>
  h3 (by rw [← psiThree_coeff_four W, h, coeff_zero])

theorem psiThree_natDegree_le : W.Ψ₃.natDegree ≤ 4 := by
  unfold WeierstrassCurve.Ψ₃
  compute_degree

theorem psiThree_roots_card_le [DecidableEq F] :
    W.Ψ₃.roots.toFinset.card ≤ 4 :=
  ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
    (psiThree_natDegree_le W)

/-! ## The tangent computation -/

/-- The doubling identity, modulo the Weierstrass equation: the numerator of
the tangent condition `addX x x s = x` is `-Ψ₃(x)`. -/
theorem tangent_numerator_eq_neg_psiThree {x y : F}
    (heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y
      = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2
        + W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
            * (2 * y + W.a₁ * x + W.a₃)
        - (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2
      = -W.Ψ₃.eval x := by
  simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, eval_ofNat]
  linear_combination (-(W.a₁ ^ 2 + 4 * W.a₂) - 12 * x) * heq

/-- **The `X`-coordinate of a nonzero three-torsion point is a root of the
three-division polynomial.** -/
theorem psiThree_eval_eq_zero_of_three_nsmul_eq_zero [DecidableEq F] {x y : F}
    (h : W.Nonsingular x y) (h3 : (3 : ℕ) • Point.some _ _ h = 0) :
    W.Ψ₃.eval x = 0 := by
  have hsum : Point.some _ _ h + Point.some _ _ h + Point.some _ _ h = 0 := by
    rw [three_nsmul, ← add_assoc] at h3; exact h3
  have hself : Point.some _ _ h + Point.some _ _ h = -Point.some _ _ h :=
    eq_neg_of_add_eq_zero_left hsum
  by_cases hy : y = W.negY x y
  · rw [Point.add_of_Y_eq rfl hy] at hself
    exact absurd (neg_eq_zero.mp hself.symm) (Point.some_ne_zero h)
  · rw [Point.add_self_of_Y_ne' hy, Point.neg_some, Point.neg_some] at hself
    have hx : W.addX x x (W.slope x x y y) = x := by injection hself
    have hdval : y - W.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
      simp only [WeierstrassCurve.Affine.negY]; ring
    have hd : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := hdval ▸ sub_ne_zero.mpr hy
    have hkey : W.slope x x y y * (2 * y + W.a₁ * x + W.a₃)
        = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, hdval]
      exact div_mul_cancel₀ _ hd
    rw [WeierstrassCurve.Affine.addX] at hx
    have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y
        = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (WeierstrassCurve.Affine.equation_iff x y).mp h.left
    have hx2 : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2
        + W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
            * (2 * y + W.a₁ * x + W.a₃)
        - (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
      linear_combination (2 * y + W.a₁ * x + W.a₃) ^ 2 * hx
        - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
            + W.slope x x y y * (2 * y + W.a₁ * x + W.a₃)
            + W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hkey
    rw [tangent_numerator_eq_neg_psiThree W heq] at hx2
    exact neg_eq_zero.mp hx2

/-! ## Counting the points -/

/-- For a fixed `X`-coordinate `x`, the monic quadratic whose roots are the
possible `Y`-coordinates of a point of the curve above `x`. -/
noncomputable def fibrePoly (x : F) : F[X] :=
  X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

theorem fibrePoly_monic (x : F) : (fibrePoly W x).Monic := by
  unfold fibrePoly; monicity!

theorem fibrePoly_natDegree (x : F) : (fibrePoly W x).natDegree = 2 := by
  unfold fibrePoly; compute_degree!

theorem fibrePoly_roots_card_le [DecidableEq F] (x : F) :
    (fibrePoly W x).roots.toFinset.card ≤ 2 := by
  refine ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans ?_
  rw [fibrePoly_natDegree]

theorem fibrePoly_eval_eq_zero {x y : F} (heq : W.Equation x y) :
    (fibrePoly W x).eval y = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [fibrePoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination heq

/-- All candidate coordinate pairs of a nonzero three-torsion point. -/
noncomputable def torsionCoords [DecidableEq F] : Finset (F × F) :=
  W.Ψ₃.roots.toFinset.biUnion fun x =>
    (fibrePoly W x).roots.toFinset.image (Prod.mk x)

theorem torsionCoords_card_le_eight [DecidableEq F] :
    (torsionCoords W).card ≤ 8 := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ x ∈ W.Ψ₃.roots.toFinset,
        ((fibrePoly W x).roots.toFinset.image (Prod.mk x)).card
      ≤ ∑ _x ∈ W.Ψ₃.roots.toFinset, 2 :=
        Finset.sum_le_sum fun x _ =>
          Finset.card_image_le.trans (fibrePoly_roots_card_le W x)
    _ ≤ 8 := by
        rw [Finset.sum_const, smul_eq_mul]
        have := psiThree_roots_card_le W
        omega

/-- The affine coordinates of a point, with `none` at the point at infinity. -/
def pointCoords : W.Point → Option (F × F)
  | .zero => none
  | @Point.some _ _ _ x y _ => Option.some (x, y)

theorem pointCoords_injective : Function.Injective (pointCoords W) := by
  rintro (_ | ⟨x₁, y₁⟩) (_ | ⟨x₂, y₂⟩) h <;> simp_all [pointCoords]

/-- The candidate target of the coordinate map on three-torsion points. -/
noncomputable def torsionCoordsOption [DecidableEq F] : Finset (Option (F × F)) :=
  insert none ((torsionCoords W).image Option.some)

theorem torsionCoordsOption_card_le_nine [DecidableEq F] :
    (torsionCoordsOption W).card ≤ 9 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have := (Finset.card_image_le (s := torsionCoords W)
    (f := (Option.some : F × F → Option (F × F)))).trans
      (torsionCoords_card_le_eight W)
  omega

theorem pointCoords_mem_torsionCoordsOption [DecidableEq F] (h3 : (3 : F) ≠ 0)
    {P : W.Point} (hP : (3 : ℕ) • P = 0) :
    pointCoords W P ∈ torsionCoordsOption W := by
  match P with
  | .zero => simp [pointCoords, torsionCoordsOption]
  | @Point.some _ _ _ x y hns =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
      refine Finset.mem_biUnion.mpr ⟨x, ?_, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
      · refine Multiset.mem_toFinset.mpr ((mem_roots (psiThree_ne_zero W h3)).mpr ?_)
        exact psiThree_eval_eq_zero_of_three_nsmul_eq_zero W hns hP
      · refine Multiset.mem_toFinset.mpr
          ((mem_roots (fibrePoly_monic W x).ne_zero).mpr ?_)
        exact fibrePoly_eval_eq_zero W hns.left

theorem pointCoords_image_subset [DecidableEq F] (h3 : (3 : F) ≠ 0) :
    pointCoords W '' {P : W.Point | (3 : ℕ) • P = 0}
      ⊆ ↑(torsionCoordsOption W) := by
  rintro _ ⟨P, hP, rfl⟩
  exact pointCoords_mem_torsionCoordsOption W h3 hP

/-- **The three-torsion of a Weierstrass curve over a field of characteristic
different from three is finite.** -/
theorem threeTorsion_finite [DecidableEq F] (h3 : (3 : F) ≠ 0) :
    {P : W.Point | (3 : ℕ) • P = 0}.Finite :=
  Set.Finite.of_finite_image
    (((torsionCoordsOption W).finite_toSet).subset (pointCoords_image_subset W h3))
    ((pointCoords_injective W).injOn)

/-- **The three-torsion of a Weierstrass curve over a field of characteristic
different from three has at most nine points.** -/
theorem threeTorsion_ncard_le_nine [DecidableEq F] (h3 : (3 : F) ≠ 0) :
    {P : W.Point | (3 : ℕ) • P = 0}.ncard ≤ 9 := by
  have hinj : Set.InjOn (pointCoords W) {P : W.Point | (3 : ℕ) • P = 0} :=
    (pointCoords_injective W).injOn
  have hsub := pointCoords_image_subset W h3
  calc {P : W.Point | (3 : ℕ) • P = 0}.ncard
      = (pointCoords W '' {P : W.Point | (3 : ℕ) • P = 0}).ncard :=
        (hinj.ncard_image).symm
    _ ≤ (↑(torsionCoordsOption W) : Set (Option (F × F))).ncard :=
        Set.ncard_le_ncard hsub (torsionCoordsOption W).finite_toSet
    _ = (torsionCoordsOption W).card := Set.ncard_coe_finset _
    _ ≤ 9 := torsionCoordsOption_card_le_nine W

end EllipticCurveThreeTorsion
end VasiuICM
