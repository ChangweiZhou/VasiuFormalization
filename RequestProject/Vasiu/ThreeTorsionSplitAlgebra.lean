import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ext

/-!
# Splitting of a totally split three-torsion algebra

Let `R` be a commutative ring in which `3` is invertible and let

`Y² + a₁XY + a₃Y = X³`

be a Weierstrass equation over `R` whose three-division polynomial splits
completely into four `x`-coordinates `xs 0, …, xs 3` with pairwise unit
differences, each carrying two `y`-coordinates `ys k false`, `ys k true` whose
difference is a unit.  This module proves that the affine coordinate algebra of
the three-torsion subscheme,

`R[X,Y] / (Y² + a₁XY + a₃Y - X³, 3∏(X - xs k))`,

is *free of rank eight and split*: evaluation at the eight sections is a ring
isomorphism onto `Fin 4 × Bool → R`.  Geometrically this says that the
three-torsion subscheme, away from the origin, is the disjoint union of eight
copies of the base, i.e. the eight sections are a complete set of
"constant" points, and that this holds after an arbitrary base change (the data
transports along any ring homomorphism, and so does the isomorphism).

The construction is explicit: Lagrange interpolation in the `x`-coordinate and
the Weierstrass involution in the `y`-coordinate produce eight orthogonal
idempotents summing to `1`.
-/

namespace VasiuICM
namespace ThreeTorsionSplitAlgebra

open MvPolynomial

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
/-- A Weierstrass equation `Y² + a₁XY + a₃Y = X³` over `R` together with a
complete list of the eight affine three-torsion sections, in totally split
position. -/
structure TorsionData (R : Type*) [CommRing R] where
  /-- the `a₁` coefficient -/
  a1 : R
  /-- the `a₃` coefficient -/
  a3 : R
  /-- the four `x`-coordinates of the affine three-torsion -/
  xs : Fin 4 → R
  /-- the two `y`-coordinates over each `x`-coordinate -/
  ys : Fin 4 → Bool → R
  /-- `3` is invertible on the base -/
  three_isUnit : IsUnit (3 : R)
  /-- the four `x`-coordinates are pairwise distinct, in the strong sense -/
  xs_sub_isUnit : ∀ {k j : Fin 4}, k ≠ j → IsUnit (xs k - xs j)
  /-- no section is two-torsion -/
  ys_sub_isUnit : ∀ k : Fin 4, IsUnit (ys k false - ys k true)
  /-- every section lies on the Weierstrass curve -/
  equation : ∀ (k : Fin 4) (s : Bool),
    ys k s ^ 2 + a1 * xs k * ys k s + a3 * ys k s = xs k ^ 3
  /-- the two sections over a common `x`-coordinate are exchanged by the
  Weierstrass involution -/
  ys_sum : ∀ k : Fin 4, ys k false + ys k true + a1 * xs k + a3 = 0

namespace TorsionData

noncomputable section

variable {R : Type*} [CommRing R] (D : TorsionData R)

/-! ## The three-torsion algebra -/

/-- The Weierstrass polynomial. -/
def eqPoly : MvPolynomial (Fin 2) R :=
  X 1 ^ 2 + C D.a1 * X 0 * X 1 + C D.a3 * X 1 - X 0 ^ 3

/-- The three-division polynomial in split form. -/
def divPoly : MvPolynomial (Fin 2) R :=
  3 * ∏ k : Fin 4, (X 0 - C (D.xs k))

/-- The ideal cutting out the affine three-torsion. -/
def torsionIdeal : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {D.eqPoly, D.divPoly}

/-- The affine coordinate algebra of the three-torsion subscheme away from the
origin. -/
abbrev Alg := MvPolynomial (Fin 2) R ⧸ D.torsionIdeal

/-- The coordinate `x` in the three-torsion algebra. -/
def xgen : D.Alg := Ideal.Quotient.mk D.torsionIdeal (X 0)

/-- The coordinate `y` in the three-torsion algebra. -/
def ygen : D.Alg := Ideal.Quotient.mk D.torsionIdeal (X 1)

/-- Structure map of the three-torsion algebra. -/
def am (r : R) : D.Alg := algebraMap R D.Alg r

@[simp] theorem am_mk (r : R) :
    Ideal.Quotient.mk D.torsionIdeal (C r) = D.am r := rfl

@[simp] theorem am_add (r r' : R) : D.am (r + r') = D.am r + D.am r' := by
  simp [am]

@[simp] theorem am_mul (r r' : R) : D.am (r * r') = D.am r * D.am r' := by
  simp [am]

@[simp] theorem am_sub (r r' : R) : D.am (r - r') = D.am r - D.am r' := by
  simp [am]

@[simp] theorem am_one : D.am 1 = 1 := by simp [am]

@[simp] theorem am_zero : D.am 0 = 0 := by simp [am]

@[simp] theorem am_pow (r : R) (n : ℕ) : D.am (r ^ n) = D.am r ^ n := by
  simp [am]

theorem am_neg (r : R) : D.am (-r) = -D.am r := by simp [am]

/-- The Weierstrass relation holds in the three-torsion algebra. -/
theorem curve_rel :
    D.ygen ^ 2 + D.am D.a1 * D.xgen * D.ygen + D.am D.a3 * D.ygen
      = D.xgen ^ 3 := by
  have h : Ideal.Quotient.mk D.torsionIdeal D.eqPoly = 0 := by
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ?_)
    exact Set.mem_insert _ _
  simp only [eqPoly, map_add, map_sub, map_mul, map_pow, am_mk] at h
  have hx : Ideal.Quotient.mk D.torsionIdeal (X 0) = D.xgen := rfl
  have hy : Ideal.Quotient.mk D.torsionIdeal (X 1) = D.ygen := rfl
  rw [hx, hy] at h
  linear_combination h

/-- The three-division relation holds in the three-torsion algebra. -/
theorem prod_rel : ∏ k : Fin 4, (D.xgen - D.am (D.xs k)) = 0 := by
  have h : Ideal.Quotient.mk D.torsionIdeal D.divPoly = 0 := by
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ?_)
    exact Set.mem_insert_of_mem _ rfl
  have h3 : IsUnit ((3 : R)) := D.three_isUnit
  have h3' : IsUnit (D.am (3 : R)) := h3.map (algebraMap R D.Alg)
  refine h3'.mul_right_eq_zero.mp ?_
  have hx : Ideal.Quotient.mk D.torsionIdeal (X 0) = D.xgen := rfl
  simp only [divPoly, map_mul, map_prod, map_sub, map_ofNat, hx, am_mk] at h
  have : D.am (3 : R) = (3 : D.Alg) := map_ofNat (algebraMap R D.Alg) 3
  rw [this]
  exact h

/-! ## Lagrange idempotents -/

/-- The linear factors of the split three-division polynomial. -/
def gg (k : Fin 4) : D.Alg := D.xgen - D.am (D.xs k)

theorem full_rel : D.gg 0 * D.gg 1 * D.gg 2 * D.gg 3 = 0 := by
  have h := D.prod_rel
  rw [Fin.prod_univ_four] at h
  simpa only [gg] using! h

/-- The `k`-th Lagrange numerator. -/
def Pfun : Fin 4 → D.Alg
  | 0 => D.gg 1 * D.gg 2 * D.gg 3
  | 1 => D.gg 0 * D.gg 2 * D.gg 3
  | 2 => D.gg 0 * D.gg 1 * D.gg 3
  | 3 => D.gg 0 * D.gg 1 * D.gg 2

/-- The `k`-th Lagrange denominator. -/
def dd : Fin 4 → R
  | 0 => (D.xs 0 - D.xs 1) * (D.xs 0 - D.xs 2) * (D.xs 0 - D.xs 3)
  | 1 => (D.xs 1 - D.xs 0) * (D.xs 1 - D.xs 2) * (D.xs 1 - D.xs 3)
  | 2 => (D.xs 2 - D.xs 0) * (D.xs 2 - D.xs 1) * (D.xs 2 - D.xs 3)
  | 3 => (D.xs 3 - D.xs 0) * (D.xs 3 - D.xs 1) * (D.xs 3 - D.xs 2)

/-- The complementary product of Lagrange denominators. -/
def ee : Fin 4 → R
  | 0 => D.dd 1 * D.dd 2 * D.dd 3
  | 1 => D.dd 0 * D.dd 2 * D.dd 3
  | 2 => D.dd 0 * D.dd 1 * D.dd 3
  | 3 => D.dd 0 * D.dd 1 * D.dd 2

theorem dd_isUnit : ∀ k : Fin 4, IsUnit (D.dd k)
  | 0 => by
      simp only [dd]
      exact ((D.xs_sub_isUnit (by decide)).mul
        (D.xs_sub_isUnit (by decide))).mul (D.xs_sub_isUnit (by decide))
  | 1 => by
      simp only [dd]
      exact ((D.xs_sub_isUnit (by decide)).mul
        (D.xs_sub_isUnit (by decide))).mul (D.xs_sub_isUnit (by decide))
  | 2 => by
      simp only [dd]
      exact ((D.xs_sub_isUnit (by decide)).mul
        (D.xs_sub_isUnit (by decide))).mul (D.xs_sub_isUnit (by decide))
  | 3 => by
      simp only [dd]
      exact ((D.xs_sub_isUnit (by decide)).mul
        (D.xs_sub_isUnit (by decide))).mul (D.xs_sub_isUnit (by decide))

/-- Inverse of the `k`-th Lagrange denominator. -/
noncomputable def ddInv (k : Fin 4) : R := ((D.dd_isUnit k).unit⁻¹ : Rˣ)

theorem dd_mul_ddInv (k : Fin 4) : D.dd k * D.ddInv k = 1 :=
  (D.dd_isUnit k).mul_val_inv

/-- Difference of the two `y`-coordinates over `xs k`. -/
def dy (k : Fin 4) : R := D.ys k false - D.ys k true

/-- Inverse of the difference of the two `y`-coordinates over `xs k`. -/
noncomputable def dyInv (k : Fin 4) : R := ((D.ys_sub_isUnit k).unit⁻¹ : Rˣ)

theorem dy_mul_dyInv (k : Fin 4) : D.dy k * D.dyInv k = 1 :=
  (D.ys_sub_isUnit k).mul_val_inv

theorem Pfun_mul_gg : ∀ k : Fin 4, D.Pfun k * D.gg k = 0
  | 0 => by simp only [Pfun]; linear_combination D.full_rel
  | 1 => by simp only [Pfun]; linear_combination D.full_rel
  | 2 => by simp only [Pfun]; linear_combination D.full_rel
  | 3 => by simp only [Pfun]; linear_combination D.full_rel

theorem Pfun_mul_Pfun : ∀ {k j : Fin 4}, k ≠ j → D.Pfun k * D.Pfun j = 0
  | 0, 0, h => absurd rfl h
  | 0, 1, _ => by
      simp only [Pfun]; linear_combination (D.gg 2 * D.gg 3) * D.full_rel
  | 0, 2, _ => by
      simp only [Pfun]; linear_combination (D.gg 1 * D.gg 3) * D.full_rel
  | 0, 3, _ => by
      simp only [Pfun]; linear_combination (D.gg 1 * D.gg 2) * D.full_rel
  | 1, 0, _ => by
      simp only [Pfun]; linear_combination (D.gg 2 * D.gg 3) * D.full_rel
  | 1, 1, h => absurd rfl h
  | 1, 2, _ => by
      simp only [Pfun]; linear_combination (D.gg 0 * D.gg 3) * D.full_rel
  | 1, 3, _ => by
      simp only [Pfun]; linear_combination (D.gg 0 * D.gg 2) * D.full_rel
  | 2, 0, _ => by
      simp only [Pfun]; linear_combination (D.gg 1 * D.gg 3) * D.full_rel
  | 2, 1, _ => by
      simp only [Pfun]; linear_combination (D.gg 0 * D.gg 3) * D.full_rel
  | 2, 2, h => absurd rfl h
  | 2, 3, _ => by
      simp only [Pfun]; linear_combination (D.gg 0 * D.gg 1) * D.full_rel
  | 3, 0, _ => by
      simp only [Pfun]; linear_combination (D.gg 1 * D.gg 2) * D.full_rel
  | 3, 1, _ => by
      simp only [Pfun]; linear_combination (D.gg 0 * D.gg 2) * D.full_rel
  | 3, 2, _ => by
      simp only [Pfun]; linear_combination (D.gg 0 * D.gg 1) * D.full_rel
  | 3, 3, h => absurd rfl h

theorem dd_mul_ee : ∀ k : Fin 4,
    D.dd k * D.ee k = D.dd 0 * D.dd 1 * D.dd 2 * D.dd 3
  | 0 => by simp only [ee]; ring
  | 1 => by simp only [ee]; ring
  | 2 => by simp only [ee]; ring
  | 3 => by simp only [ee]; ring

/-- The Lagrange partition of unity. -/
theorem lagrange : ∑ k : Fin 4, D.am (D.ddInv k) * D.Pfun k = 1 := by
  have hu : IsUnit (D.am (D.dd 0 * D.dd 1 * D.dd 2 * D.dd 3)) :=
    (((D.dd_isUnit 0).mul (D.dd_isUnit 1)).mul (D.dd_isUnit 2)).mul
      (D.dd_isUnit 3) |>.map (algebraMap R D.Alg)
  refine hu.mul_left_cancel ?_
  have key : ∀ k : Fin 4,
      D.am (D.dd 0 * D.dd 1 * D.dd 2 * D.dd 3) * D.am (D.ddInv k)
        = D.am (D.ee k) := by
    intro k
    rw [← D.am_mul, ← D.dd_mul_ee k]
    congr 1
    calc D.dd k * D.ee k * D.ddInv k = (D.dd k * D.ddInv k) * D.ee k := by ring
      _ = D.ee k := by rw [D.dd_mul_ddInv k, one_mul]
  rw [Finset.mul_sum, mul_one]
  have hrw : ∀ k : Fin 4,
      D.am (D.dd 0 * D.dd 1 * D.dd 2 * D.dd 3) * (D.am (D.ddInv k) * D.Pfun k)
        = D.am (D.ee k) * D.Pfun k := by
    intro k; rw [← mul_assoc, key k]
  rw [Fin.sum_univ_four, hrw 0, hrw 1, hrw 2, hrw 3]
  simp only [ee, dd, Pfun, gg, am_mul, am_sub]
  ring

/-! ## The eight idempotents -/

/-- The signed inverse of the vertical difference. -/
def ysgn (k : Fin 4) : Bool → R
  | false => D.dyInv k
  | true => -D.dyInv k

/-- The idempotent supported at the section `(k, s)`. -/
def idem (i : Fin 4 × Bool) : D.Alg :=
  D.am (D.ddInv i.1) * D.Pfun i.1 * (D.ygen - D.am (D.ys i.1 (!i.2)))
    * D.am (D.ysgn i.1 i.2)

theorem ys_mul (k : Fin 4) : D.ys k false * D.ys k true = -D.xs k ^ 3 := by
  have h0 := D.equation k false
  have hs := D.ys_sum k
  linear_combination (D.ys k false) * hs - h0

/-- The factorization of the vertical quadratic over each `x`-coordinate. -/
theorem y_factor (k : Fin 4) :
    (D.ygen - D.am (D.ys k false)) * (D.ygen - D.am (D.ys k true))
      = D.gg k * (D.xgen ^ 2 + D.xgen * D.am (D.xs k) + D.am (D.xs k) ^ 2
        - D.am D.a1 * D.ygen) := by
  have hsum : D.am (D.ys k false) + D.am (D.ys k true)
      = -(D.am D.a1 * D.am (D.xs k)) - D.am D.a3 := by
    have := congrArg D.am (D.ys_sum k)
    simp only [am_add, am_mul, am_zero] at this
    linear_combination this
  have hprod : D.am (D.ys k false) * D.am (D.ys k true)
      = -D.am (D.xs k) ^ 3 := by
    have := congrArg D.am (D.ys_mul k)
    simpa only [am_mul, am_neg, am_pow] using! this
  simp only [gg]
  linear_combination (-D.ygen) * hsum + hprod + D.curve_rel


/-! ## Idempotent calculus -/

theorem idem_mul_gg (i : Fin 4 × Bool) : D.idem i * D.gg i.1 = 0 := by
  have h := D.Pfun_mul_gg i.1
  simp only [idem]
  linear_combination (D.am (D.ddInv i.1) * (D.ygen - D.am (D.ys i.1 (!i.2)))
    * D.am (D.ysgn i.1 i.2)) * h

theorem idem_mul_xgen (i : Fin 4 × Bool) :
    D.idem i * D.xgen = D.am (D.xs i.1) * D.idem i := by
  have h := D.idem_mul_gg i
  simp only [gg] at h
  linear_combination h

theorem idem_mul_ygen (i : Fin 4 × Bool) :
    D.idem i * D.ygen = D.am (D.ys i.1 i.2) * D.idem i := by
  obtain ⟨k, s⟩ := i
  have hy := D.y_factor k
  have hp := D.Pfun_mul_gg k
  cases s
  · simp only [idem, ysgn, Bool.not_false]
    linear_combination (D.am (D.ddInv k) * D.am (D.dyInv k) * D.Pfun k) * hy
      + (D.am (D.ddInv k) * D.am (D.dyInv k)
        * (D.xgen ^ 2 + D.xgen * D.am (D.xs k) + D.am (D.xs k) ^ 2
          - D.am D.a1 * D.ygen)) * hp
  · simp only [idem, ysgn, Bool.not_true]
    linear_combination (D.am (D.ddInv k) * D.am (-D.dyInv k) * D.Pfun k) * hy
      + (D.am (D.ddInv k) * D.am (-D.dyInv k)
        * (D.xgen ^ 2 + D.xgen * D.am (D.xs k) + D.am (D.xs k) ^ 2
          - D.am D.a1 * D.ygen)) * hp

theorem sum_idem : ∑ i : Fin 4 × Bool, D.idem i = 1 := by
  rw [Fintype.sum_prod_type]
  have key : ∀ k : Fin 4, ∑ s : Bool, D.idem (k, s)
      = D.am (D.ddInv k) * D.Pfun k := by
    intro k
    have h : D.am (D.dyInv k) * (D.am (D.ys k false) - D.am (D.ys k true))
        = 1 := by
      rw [← D.am_sub, ← D.am_mul]
      have hd : D.dyInv k * (D.ys k false - D.ys k true) = 1 := by
        have := D.dy_mul_dyInv k
        simp only [dy] at this
        linear_combination this
      rw [hd, D.am_one]
    rw [Fintype.sum_bool]
    simp only [idem, ysgn, Bool.not_false, Bool.not_true, D.am_neg]
    linear_combination (D.am (D.ddInv k) * D.Pfun k) * h
  rw [Finset.sum_congr rfl (fun k _ => key k)]
  exact D.lagrange

theorem idem_mul_idem_of_ne {i j : Fin 4 × Bool} (h : i ≠ j) :
    D.idem i * D.idem j = 0 := by
  by_cases hk : i.1 = j.1
  · have hs : i.2 ≠ j.2 := fun hs => h (Prod.ext hk hs)
    obtain ⟨k, s⟩ := i
    obtain ⟨k', s'⟩ := j
    simp only at hk hs
    subst hk
    have hy := D.y_factor k
    have hp := D.Pfun_mul_gg k
    cases s <;> cases s'
    · exact absurd rfl hs
    · simp only [idem, ysgn, Bool.not_false, Bool.not_true]
      linear_combination (D.am (D.ddInv k) * D.am (D.dyInv k)
          * D.am (D.ddInv k) * D.am (-D.dyInv k) * D.Pfun k * D.Pfun k) * hy
        + (D.am (D.ddInv k) * D.am (D.dyInv k) * D.am (D.ddInv k)
          * D.am (-D.dyInv k) * D.Pfun k
          * (D.xgen ^ 2 + D.xgen * D.am (D.xs k) + D.am (D.xs k) ^ 2
            - D.am D.a1 * D.ygen)) * hp
    · simp only [idem, ysgn, Bool.not_false, Bool.not_true]
      linear_combination (D.am (D.ddInv k) * D.am (-D.dyInv k)
          * D.am (D.ddInv k) * D.am (D.dyInv k) * D.Pfun k * D.Pfun k) * hy
        + (D.am (D.ddInv k) * D.am (-D.dyInv k) * D.am (D.ddInv k)
          * D.am (D.dyInv k) * D.Pfun k
          * (D.xgen ^ 2 + D.xgen * D.am (D.xs k) + D.am (D.xs k) ^ 2
            - D.am D.a1 * D.ygen)) * hp
    · exact absurd rfl hs
  · have hp := D.Pfun_mul_Pfun hk
    simp only [idem]
    linear_combination (D.am (D.ddInv i.1) * (D.ygen - D.am (D.ys i.1 (!i.2)))
      * D.am (D.ysgn i.1 i.2) * D.am (D.ddInv j.1)
      * (D.ygen - D.am (D.ys j.1 (!j.2))) * D.am (D.ysgn j.1 j.2)) * hp

theorem idem_mul_self (i : Fin 4 × Bool) : D.idem i * D.idem i = D.idem i := by
  have h : ∑ j : Fin 4 × Bool, D.idem i * D.idem j = D.idem i := by
    rw [← Finset.mul_sum, D.sum_idem, mul_one]
  have h2 : ∑ j : Fin 4 × Bool, D.idem i * D.idem j = D.idem i * D.idem i :=
    Finset.sum_eq_single i (fun j _ hj => D.idem_mul_idem_of_ne (Ne.symm hj))
      (fun hi => absurd (Finset.mem_univ i) hi)
  exact h2.symm.trans h

/-! ## Evaluation at the eight sections -/

theorem eval_mem_ker (i : Fin 4 × Bool) :
    D.torsionIdeal ≤ RingHom.ker
      (MvPolynomial.eval₂Hom (RingHom.id R) ![D.xs i.1, D.ys i.1 i.2]) := by
  rw [torsionIdeal, Ideal.span_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · simp only [SetLike.mem_coe, RingHom.mem_ker, eqPoly, map_add, map_sub,
      map_mul, map_pow, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination D.equation i.1 i.2
  · simp only [SetLike.mem_coe, RingHom.mem_ker, divPoly, map_mul, map_prod,
      map_sub, map_ofNat, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply,
      Matrix.cons_val_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i.1) (by ring), mul_zero]

/-- Evaluation of the three-torsion algebra at the section `i`. -/
def evalPt (i : Fin 4 × Bool) : D.Alg →+* R :=
  Ideal.Quotient.lift D.torsionIdeal
    (MvPolynomial.eval₂Hom (RingHom.id R) ![D.xs i.1, D.ys i.1 i.2])
    (fun _ ha => D.eval_mem_ker i ha)

@[simp] theorem evalPt_xgen (i : Fin 4 × Bool) :
    D.evalPt i D.xgen = D.xs i.1 := by
  unfold evalPt xgen
  erw [Ideal.Quotient.lift_mk]
  simp

@[simp] theorem evalPt_ygen (i : Fin 4 × Bool) :
    D.evalPt i D.ygen = D.ys i.1 i.2 := by
  unfold evalPt ygen
  erw [Ideal.Quotient.lift_mk]
  simp

@[simp] theorem evalPt_am (i : Fin 4 × Bool) (r : R) :
    D.evalPt i (D.am r) = r := by
  show D.evalPt i (Ideal.Quotient.mk D.torsionIdeal (C r)) = r
  unfold evalPt
  erw [Ideal.Quotient.lift_mk]
  simp only [eval₂Hom_C, RingHom.id_apply]

@[simp] theorem evalPt_gg (i : Fin 4 × Bool) (j : Fin 4) :
    D.evalPt i (D.gg j) = D.xs i.1 - D.xs j := by
  simp only [gg, map_sub, evalPt_xgen, evalPt_am]

theorem evalPt_Pfun_self : ∀ (k : Fin 4) (s : Bool),
    D.evalPt (k, s) (D.Pfun k) = D.dd k
  | 0, _ => by simp only [Pfun, map_mul, evalPt_gg, dd]
  | 1, _ => by simp only [Pfun, map_mul, evalPt_gg, dd]
  | 2, _ => by simp only [Pfun, map_mul, evalPt_gg, dd]
  | 3, _ => by simp only [Pfun, map_mul, evalPt_gg, dd]

theorem evalPt_Pfun_ne : ∀ (k j : Fin 4) (s : Bool), k ≠ j →
    D.evalPt (k, s) (D.Pfun j) = 0
  | 0, 0, _, h => absurd rfl h
  | 0, 1, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 0, 2, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 0, 3, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 1, 0, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 1, 1, _, h => absurd rfl h
  | 1, 2, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 1, 3, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 2, 0, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 2, 1, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 2, 2, _, h => absurd rfl h
  | 2, 3, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 3, 0, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 3, 1, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 3, 2, _, _ => by simp only [Pfun, map_mul, evalPt_gg]; ring
  | 3, 3, _, h => absurd rfl h

theorem evalPt_idem (i j : Fin 4 × Bool) :
    D.evalPt j (D.idem i) = if i = j then 1 else 0 := by
  obtain ⟨k, s⟩ := i
  obtain ⟨k', s'⟩ := j
  by_cases hk : k' = k
  · subst hk
    have h1 : D.ddInv k' * D.dd k' = 1 := by
      rw [mul_comm]; exact D.dd_mul_ddInv k'
    have hval : D.evalPt (k', s') (D.idem (k', s))
        = (D.ys k' s' - D.ys k' (!s)) * D.ysgn k' s := by
      simp only [idem, map_mul, map_sub, evalPt_am, evalPt_ygen,
        evalPt_Pfun_self]
      linear_combination ((D.ys k' s' - D.ys k' (!s)) * D.ysgn k' s) * h1
    rw [hval]
    have h2 := D.dy_mul_dyInv k'
    simp only [dy] at h2
    cases s <;> cases s' <;>
      simp only [ysgn, Bool.not_false, Bool.not_true, Prod.mk.injEq,
        and_self, and_true, if_true, if_false, sub_self, zero_mul,
        Bool.false_eq_true, and_false, ite_false, ite_true, reduceCtorEq]
    · linear_combination h2
    · linear_combination h2
  · have hz := D.evalPt_Pfun_ne k' k s' (fun hc => hk hc)
    have : D.evalPt (k', s') (D.idem (k, s)) = 0 := by
      simp only [idem, map_mul, map_sub, evalPt_am, evalPt_ygen, hz]
      ring
    rw [this, if_neg]
    intro hcon
    exact hk (congrArg Prod.fst hcon).symm

/-! ## The splitting isomorphism -/

/-- Evaluation at the eight sections, as a single ring homomorphism. -/
def Phi : D.Alg →+* (Fin 4 × Bool → R) := RingHom.pi fun i => D.evalPt i

@[simp] theorem Phi_apply (z : D.Alg) (i : Fin 4 × Bool) :
    D.Phi z i = D.evalPt i z := rfl

/-- Each idempotent localizes the algebra at its section. -/
theorem idem_mul_X (i : Fin 4 × Bool) : ∀ n : Fin 2,
    D.idem i * Ideal.Quotient.mk D.torsionIdeal (X n)
      = D.am (D.evalPt i (Ideal.Quotient.mk D.torsionIdeal (X n))) * D.idem i
  | 0 => by
      show D.idem i * D.xgen
        = D.am (D.evalPt i D.xgen) * D.idem i
      rw [D.idem_mul_xgen i, evalPt_xgen]
  | 1 => by
      show D.idem i * D.ygen
        = D.am (D.evalPt i D.ygen) * D.idem i
      rw [D.idem_mul_ygen i, evalPt_ygen]

theorem idem_mul (i : Fin 4 × Bool) (z : D.Alg) :
    D.idem i * z = D.am (D.evalPt i z) * D.idem i := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  · induction p using MvPolynomial.induction_on with
    | C a =>
      have h : Ideal.Quotient.mk D.torsionIdeal (C a) = D.am a := rfl
      rw [h, evalPt_am]
      ring
    | add p q hp hq =>
      rw [map_add, mul_add, hp, hq, map_add, D.am_add]
      ring
    | mul_X p n hp =>
      simp only [map_mul]
      rw [← mul_assoc, hp, mul_assoc, D.idem_mul_X i n, ← mul_assoc,
        ← D.am_mul]

theorem Phi_injective : Function.Injective D.Phi := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : z = ∑ i : Fin 4 × Bool, D.idem i * z := by
    rw [← Finset.sum_mul, D.sum_idem, one_mul]
  have h2 : ∀ i : Fin 4 × Bool, D.idem i * z = 0 := by
    intro i
    rw [D.idem_mul i z]
    have : D.evalPt i z = 0 := by
      have := congrFun hz i
      simpa using! this
    rw [this, D.am_zero, zero_mul]
  rw [h1, Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_const_zero]

theorem Phi_surjective : Function.Surjective D.Phi := by
  intro f
  refine ⟨∑ i : Fin 4 × Bool, D.am (f i) * D.idem i, ?_⟩
  funext j
  simp only [Phi_apply, map_sum, map_mul, evalPt_am, evalPt_idem]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg hi, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **The three-torsion algebra is split**: evaluation at the eight sections is
an isomorphism onto the product of eight copies of the base. -/
def equivPi : D.Alg ≃+* (Fin 4 × Bool → R) :=
  RingEquiv.ofBijective D.Phi ⟨D.Phi_injective, D.Phi_surjective⟩

@[simp] theorem equivPi_apply (z : D.Alg) (i : Fin 4 × Bool) :
    D.equivPi z i = D.evalPt i z := rfl

/-! ## Arbitrary base change -/

variable {R' : Type*} [CommRing R']

/-- Transport of the torsion data along an arbitrary ring homomorphism: the
base change of the situation to `Spec R'`. -/
def mapData (φ : R →+* R') : TorsionData R' where
  a1 := φ D.a1
  a3 := φ D.a3
  xs k := φ (D.xs k)
  ys k s := φ (D.ys k s)
  three_isUnit := by simpa only [map_ofNat] using! D.three_isUnit.map φ
  xs_sub_isUnit h := by
    simpa only [map_sub] using! (D.xs_sub_isUnit h).map φ
  ys_sub_isUnit k := by
    simpa only [map_sub] using! (D.ys_sub_isUnit k).map φ
  equation k s := by
    have h := congrArg φ (D.equation k s)
    simpa only [map_add, map_mul, map_pow] using! h
  ys_sum k := by
    have h := congrArg φ (D.ys_sum k)
    simpa only [map_add, map_mul, map_zero] using! h

@[simp] theorem mapData_xs (φ : R →+* R') (k : Fin 4) :
    (D.mapData φ).xs k = φ (D.xs k) := rfl

@[simp] theorem mapData_ys (φ : R →+* R') (k : Fin 4) (s : Bool) :
    (D.mapData φ).ys k s = φ (D.ys k s) := rfl

theorem map_eqPoly (φ : R →+* R') :
    MvPolynomial.map φ D.eqPoly = (D.mapData φ).eqPoly := by
  simp only [eqPoly, map_add, map_sub, map_mul, map_pow, MvPolynomial.map_X,
    MvPolynomial.map_C]
  rfl

theorem map_divPoly (φ : R →+* R') :
    MvPolynomial.map φ D.divPoly = (D.mapData φ).divPoly := by
  simp only [divPoly, map_mul, map_prod, map_sub, MvPolynomial.map_X,
    MvPolynomial.map_C, map_ofNat]
  rfl

theorem mapData_ker (φ : R →+* R') :
    D.torsionIdeal ≤ RingHom.ker
      (((Ideal.Quotient.mk (D.mapData φ).torsionIdeal).comp
        (MvPolynomial.map φ))) := by
  rw [torsionIdeal, Ideal.span_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply,
      map_eqPoly]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert _ _))
  · simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply,
      map_divPoly]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- The canonical comparison map from the three-torsion algebra to the
three-torsion algebra of the base-changed situation. -/
def baseChange (φ : R →+* R') : D.Alg →+* (D.mapData φ).Alg :=
  Ideal.Quotient.lift D.torsionIdeal
    ((Ideal.Quotient.mk (D.mapData φ).torsionIdeal).comp (MvPolynomial.map φ))
    (fun _ ha => D.mapData_ker φ ha)

@[simp] theorem baseChange_mk (φ : R →+* R') (p : MvPolynomial (Fin 2) R) :
    D.baseChange φ (Ideal.Quotient.mk D.torsionIdeal p)
      = Ideal.Quotient.mk (D.mapData φ).torsionIdeal (MvPolynomial.map φ p) :=
  rfl

/-- **Arbitrary base change compatibility.**  Evaluating a function on the
three-torsion subscheme at a section and then transporting along `φ` is the
same as transporting first and evaluating at the corresponding section of the
base-changed family. -/
theorem evalPt_baseChange (φ : R →+* R') (i : Fin 4 × Bool) (z : D.Alg) :
    (D.mapData φ).evalPt i (D.baseChange φ z) = φ (D.evalPt i z) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [baseChange_mk, MvPolynomial.map_C]
    show (D.mapData φ).evalPt i ((D.mapData φ).am (φ a))
      = φ (D.evalPt i (D.am a))
    rw [evalPt_am, evalPt_am]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp]
    congr 1
    match n with
    | 0 =>
      rw [baseChange_mk, MvPolynomial.map_X]
      show (D.mapData φ).evalPt i (D.mapData φ).xgen
        = φ (D.evalPt i D.xgen)
      rw [evalPt_xgen, evalPt_xgen]
      rfl
    | 1 =>
      rw [baseChange_mk, MvPolynomial.map_X]
      show (D.mapData φ).evalPt i (D.mapData φ).ygen
        = φ (D.evalPt i D.ygen)
      rw [evalPt_ygen, evalPt_ygen]
      rfl

/-- The splitting isomorphism is compatible with arbitrary base change. -/
theorem equivPi_baseChange (φ : R →+* R') (z : D.Alg) :
    (D.mapData φ).equivPi (D.baseChange φ z) = fun i => φ (D.equivPi z i) := by
  funext i
  exact D.evalPt_baseChange φ i z

end

end TorsionData

end ThreeTorsionSplitAlgebra
end VasiuICM

#print axioms VasiuICM.ThreeTorsionSplitAlgebra.TorsionData.equivPi
#print axioms VasiuICM.ThreeTorsionSplitAlgebra.TorsionData.Phi_injective
#print axioms VasiuICM.ThreeTorsionSplitAlgebra.TorsionData.Phi_surjective
#print axioms VasiuICM.ThreeTorsionSplitAlgebra.TorsionData.equivPi_baseChange
