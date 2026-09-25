import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Normal forms in a doubly Kummer algebra over `ℤ[ω]`, with kernel-checked identities

Iteration 2, track B (`docs/ITERATION_02_LOG.md`).  The explicit level-nine cover of the
integral level-three modular curve is a tower of cube-root extensions, and its universal
marking is written in the basis `uⁱ vʲ` (`0 ≤ i, j ≤ 2`) of
`ℤ[ω, c][u, v] / (ω² + ω + 1, u³ - κ_u, v³ - κ_v)`.  The identities it has to satisfy (the
Weierstrass equation, `3P = T`, …) are large polynomial identities in that ring.

This module provides a small verified arithmetic for that ring, so that such identities are
checked by evaluation in the kernel (`decide +kernel`) instead of by very large
`linear_combination` certificates:

* `IPoly`: integer polynomials in one variable `c`, as coefficient lists (constant term first);
* `ZW`: pairs `(p, q)` standing for `p + q ω`, multiplied with `ω² = -ω - 1`;
* `KV`: nine `ZW` coefficients of `uⁱ vʲ`, multiplied with `u³ = κ_u`, `v³ = κ_v`.

Each operation has an evaluation lemma into an arbitrary commutative ring `S` in which the
relations hold (`KV.eval_mul`, …), and `KV.eval_eq_zero_of_isZero` turns a kernel-checked
vanishing of a normal form into an equation in `S`.

No `sorry`, no axioms beyond the standard ones.
-/

namespace VasiuICM
namespace KummerNormalForm

/-! ## Integer polynomials in one variable -/

/-- An integer polynomial in one variable, as its list of coefficients (constant term first). -/
abbrev IPoly := List Int

namespace IPoly

/-- Sum of coefficient lists.  All operations are written with `List.rec` so that the kernel
evaluates them by plain iota reduction (`decide +kernel`). -/
noncomputable def add (p : IPoly) : IPoly → IPoly :=
  List.rec (motive := fun _ => IPoly → IPoly) (fun q => q)
    (fun a _ ih q => List.casesOn (motive := fun _ => IPoly) q (a :: ih [])
      (fun b q' => (a + b) :: ih q')) p

/-- Negation. -/
noncomputable def neg (p : IPoly) : IPoly := List.rec [] (fun a _ ih => (-a) :: ih) p

/-- Scalar multiple. -/
noncomputable def smul (a : Int) (q : IPoly) : IPoly := List.rec [] (fun b _ ih => (a * b) :: ih) q

/-- Product of coefficient lists. -/
noncomputable def mul (p q : IPoly) : IPoly := List.rec [] (fun a _ ih => add (smul a q) (0 :: ih)) p

/-- All coefficients vanish. -/
noncomputable def isZero (p : IPoly) : Bool := List.rec true (fun a _ ih => (a == 0) && ih) p

@[simp] theorem add_nil_left (q : IPoly) : add [] q = q := rfl
@[simp] theorem add_cons_nil (a : Int) (p : IPoly) : add (a :: p) [] = a :: add p [] := rfl
@[simp] theorem add_cons_cons (a b : Int) (p q : IPoly) :
    add (a :: p) (b :: q) = (a + b) :: add p q := rfl
@[simp] theorem neg_nil : neg [] = [] := rfl
@[simp] theorem neg_cons (a : Int) (p : IPoly) : neg (a :: p) = (-a) :: neg p := rfl
@[simp] theorem smul_nil (a : Int) : smul a [] = [] := rfl
@[simp] theorem smul_cons (a b : Int) (q : IPoly) : smul a (b :: q) = (a * b) :: smul a q := rfl
@[simp] theorem mul_nil (q : IPoly) : mul [] q = [] := rfl
@[simp] theorem mul_cons (a : Int) (p q : IPoly) : mul (a :: p) q = add (smul a q) (0 :: mul p q) :=
  rfl
@[simp] theorem isZero_nil : isZero [] = true := rfl
@[simp] theorem isZero_cons (a : Int) (p : IPoly) : isZero (a :: p) = ((a == 0) && isZero p) := rfl

variable {S : Type*} [CommRing S]

/-- Evaluation at `x` (Horner). -/
def eval (x : S) : IPoly → S
  | [] => 0
  | a :: p => (a : S) + x * eval x p

@[simp] theorem eval_nil (x : S) : eval x [] = 0 := rfl

@[simp] theorem eval_cons (x : S) (a : Int) (p : IPoly) :
    eval x (a :: p) = (a : S) + x * eval x p := rfl

theorem eval_add (x : S) : ∀ p q : IPoly, eval x (add p q) = eval x p + eval x q
  | [], q => by simp
  | a :: p, [] => by
    simp only [add_cons_nil, eval_cons, eval_add x p [], eval_nil]
    ring
  | a :: p, b :: q => by
    simp only [add_cons_cons, eval_cons, eval_add x p q, Int.cast_add]
    ring

theorem eval_neg (x : S) : ∀ p : IPoly, eval x (neg p) = -eval x p
  | [] => by simp
  | a :: p => by
    simp only [neg_cons, eval_cons, eval_neg x p, Int.cast_neg]
    ring

theorem eval_smul (x : S) (a : Int) : ∀ q : IPoly, eval x (smul a q) = (a : S) * eval x q
  | [] => by simp
  | b :: q => by
    simp only [smul_cons, eval_cons, eval_smul x a q, Int.cast_mul]
    ring

theorem eval_mul (x : S) : ∀ p q : IPoly, eval x (mul p q) = eval x p * eval x q
  | [], q => by simp
  | a :: p, q => by
    simp only [mul_cons, eval_add, eval_smul, eval_cons, eval_mul x p q, Int.cast_zero]
    ring

theorem eval_eq_zero_of_isZero (x : S) : ∀ p : IPoly, isZero p = true → eval x p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [isZero_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, eval_eq_zero_of_isZero x p h.2]

theorem eval_map {S' : Type*} [CommRing S'] (f : S →+* S') (x : S) :
    ∀ p : IPoly, f (eval x p) = eval (f x) p
  | [] => by simp
  | a :: p => by simp [eval_map f x p]

end IPoly

/-! ## Coefficients in `ℤ[ω][c]` with `ω² + ω + 1 = 0` -/

/-- The element `re + im · ω`, with `re`, `im` integer polynomials in `c`. -/
structure ZW where
  /-- The coefficient of `1`. -/
  re : IPoly
  /-- The coefficient of `ω`. -/
  im : IPoly
  deriving DecidableEq

namespace ZW

noncomputable section

/-- Sum. -/
def add (a b : ZW) : ZW := ⟨IPoly.add a.re b.re, IPoly.add a.im b.im⟩

/-- Negation. -/
def neg (a : ZW) : ZW := ⟨IPoly.neg a.re, IPoly.neg a.im⟩

/-- Product, using `ω² = -ω - 1`. -/
def mul (a b : ZW) : ZW :=
  ⟨IPoly.add (IPoly.mul a.re b.re) (IPoly.neg (IPoly.mul a.im b.im)),
    IPoly.add (IPoly.add (IPoly.mul a.re b.im) (IPoly.mul a.im b.re))
      (IPoly.neg (IPoly.mul a.im b.im))⟩

/-- Multiplication by `ω`: `ω (p + q ω) = -q + (p - q) ω`. -/
def mulW (a : ZW) : ZW := ⟨IPoly.neg a.im, IPoly.add a.re (IPoly.neg a.im)⟩

/-- The zero element. -/
def zero : ZW := ⟨[], []⟩

/-- Both coordinates vanish. -/
def isZero (a : ZW) : Bool := IPoly.isZero a.re && IPoly.isZero a.im

variable {S : Type*} [CommRing S]

/-- Evaluation at `ω := w`, `c := x`. -/
def eval (w x : S) (a : ZW) : S := a.re.eval x + w * a.im.eval x

theorem eval_add (w x : S) (a b : ZW) : (add a b).eval w x = a.eval w x + b.eval w x := by
  simp only [eval, add, IPoly.eval_add]
  ring

theorem eval_neg (w x : S) (a : ZW) : (neg a).eval w x = -a.eval w x := by
  simp only [eval, neg, IPoly.eval_neg]
  ring

theorem eval_mul {w : S} (x : S) (hw : w ^ 2 + w + 1 = 0) (a b : ZW) :
    (mul a b).eval w x = a.eval w x * b.eval w x := by
  simp only [eval, mul, IPoly.eval_add, IPoly.eval_neg, IPoly.eval_mul]
  linear_combination (-(a.im.eval x * b.im.eval x)) * hw

theorem eval_mulW {w : S} (x : S) (hw : w ^ 2 + w + 1 = 0) (a : ZW) :
    (mulW a).eval w x = w * a.eval w x := by
  simp only [eval, mulW, IPoly.eval_add, IPoly.eval_neg]
  linear_combination (-(a.im.eval x)) * hw

@[simp] theorem eval_zero (w x : S) : zero.eval w x = 0 := by simp [eval, zero]

theorem eval_eq_zero_of_isZero (w x : S) (a : ZW) (h : isZero a = true) : a.eval w x = 0 := by
  simp only [isZero, Bool.and_eq_true] at h
  simp [eval, IPoly.eval_eq_zero_of_isZero x _ h.1, IPoly.eval_eq_zero_of_isZero x _ h.2]

theorem eval_map {S' : Type*} [CommRing S'] (f : S →+* S') (w x : S) (a : ZW) :
    f (a.eval w x) = a.eval (f w) (f x) := by
  simp [eval, IPoly.eval_map]

end

end ZW

/-! ## The Kummer layer: coefficients of `uⁱ vʲ` -/

/-- An element `∑ eᵢⱼ uⁱ vʲ` (`0 ≤ i, j ≤ 2`) of the doubly Kummer algebra. -/
structure KV where
  /-- Coefficient of `u⁰ v⁰`. -/ e00 : ZW
  /-- Coefficient of `u⁰ v¹`. -/ e01 : ZW
  /-- Coefficient of `u⁰ v²`. -/ e02 : ZW
  /-- Coefficient of `u¹ v⁰`. -/ e10 : ZW
  /-- Coefficient of `u¹ v¹`. -/ e11 : ZW
  /-- Coefficient of `u¹ v²`. -/ e12 : ZW
  /-- Coefficient of `u² v⁰`. -/ e20 : ZW
  /-- Coefficient of `u² v¹`. -/ e21 : ZW
  /-- Coefficient of `u² v²`. -/ e22 : ZW
  deriving DecidableEq

namespace KV

noncomputable section

/-- A coefficient, as a constant element. -/
def ofZW (a : ZW) : KV := ⟨a, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Sum. -/
def add (a b : KV) : KV :=
  ⟨ZW.add a.e00 b.e00, ZW.add a.e01 b.e01, ZW.add a.e02 b.e02, ZW.add a.e10 b.e10,
    ZW.add a.e11 b.e11, ZW.add a.e12 b.e12, ZW.add a.e20 b.e20, ZW.add a.e21 b.e21,
    ZW.add a.e22 b.e22⟩

/-- Negation. -/
def neg (a : KV) : KV :=
  ⟨ZW.neg a.e00, ZW.neg a.e01, ZW.neg a.e02, ZW.neg a.e10, ZW.neg a.e11, ZW.neg a.e12,
    ZW.neg a.e20, ZW.neg a.e21, ZW.neg a.e22⟩

/-- Difference. -/
def sub (a b : KV) : KV := add a (neg b)

/-- Product, using `u³ = ku` and `v³ = kv`. -/
def mul (ku kv : ZW) (a b : KV) : KV where
  e00 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e00) (ZW.mul kv (ZW.mul a.e01 b.e02))) (ZW.mul kv (ZW.mul a.e02 b.e01))) (ZW.mul ku (ZW.mul a.e10 b.e20))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e11 b.e22)))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e12 b.e21)))) (ZW.mul ku (ZW.mul a.e20 b.e10))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e21 b.e12)))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e22 b.e11)))
  e01 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e01) (ZW.mul a.e01 b.e00)) (ZW.mul kv (ZW.mul a.e02 b.e02))) (ZW.mul ku (ZW.mul a.e10 b.e21))) (ZW.mul ku (ZW.mul a.e11 b.e20))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e12 b.e22)))) (ZW.mul ku (ZW.mul a.e20 b.e11))) (ZW.mul ku (ZW.mul a.e21 b.e10))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e22 b.e12)))
  e02 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e02) (ZW.mul a.e01 b.e01)) (ZW.mul a.e02 b.e00)) (ZW.mul ku (ZW.mul a.e10 b.e22))) (ZW.mul ku (ZW.mul a.e11 b.e21))) (ZW.mul ku (ZW.mul a.e12 b.e20))) (ZW.mul ku (ZW.mul a.e20 b.e12))) (ZW.mul ku (ZW.mul a.e21 b.e11))) (ZW.mul ku (ZW.mul a.e22 b.e10))
  e10 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e10) (ZW.mul kv (ZW.mul a.e01 b.e12))) (ZW.mul kv (ZW.mul a.e02 b.e11))) (ZW.mul a.e10 b.e00)) (ZW.mul kv (ZW.mul a.e11 b.e02))) (ZW.mul kv (ZW.mul a.e12 b.e01))) (ZW.mul ku (ZW.mul a.e20 b.e20))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e21 b.e22)))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e22 b.e21)))
  e11 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e11) (ZW.mul a.e01 b.e10)) (ZW.mul kv (ZW.mul a.e02 b.e12))) (ZW.mul a.e10 b.e01)) (ZW.mul a.e11 b.e00)) (ZW.mul kv (ZW.mul a.e12 b.e02))) (ZW.mul ku (ZW.mul a.e20 b.e21))) (ZW.mul ku (ZW.mul a.e21 b.e20))) (ZW.mul kv (ZW.mul ku (ZW.mul a.e22 b.e22)))
  e12 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e12) (ZW.mul a.e01 b.e11)) (ZW.mul a.e02 b.e10)) (ZW.mul a.e10 b.e02)) (ZW.mul a.e11 b.e01)) (ZW.mul a.e12 b.e00)) (ZW.mul ku (ZW.mul a.e20 b.e22))) (ZW.mul ku (ZW.mul a.e21 b.e21))) (ZW.mul ku (ZW.mul a.e22 b.e20))
  e20 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e20) (ZW.mul kv (ZW.mul a.e01 b.e22))) (ZW.mul kv (ZW.mul a.e02 b.e21))) (ZW.mul a.e10 b.e10)) (ZW.mul kv (ZW.mul a.e11 b.e12))) (ZW.mul kv (ZW.mul a.e12 b.e11))) (ZW.mul a.e20 b.e00)) (ZW.mul kv (ZW.mul a.e21 b.e02))) (ZW.mul kv (ZW.mul a.e22 b.e01))
  e21 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e21) (ZW.mul a.e01 b.e20)) (ZW.mul kv (ZW.mul a.e02 b.e22))) (ZW.mul a.e10 b.e11)) (ZW.mul a.e11 b.e10)) (ZW.mul kv (ZW.mul a.e12 b.e12))) (ZW.mul a.e20 b.e01)) (ZW.mul a.e21 b.e00)) (ZW.mul kv (ZW.mul a.e22 b.e02))
  e22 := ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.add (ZW.mul a.e00 b.e22) (ZW.mul a.e01 b.e21)) (ZW.mul a.e02 b.e20)) (ZW.mul a.e10 b.e12)) (ZW.mul a.e11 b.e11)) (ZW.mul a.e12 b.e10)) (ZW.mul a.e20 b.e02)) (ZW.mul a.e21 b.e01)) (ZW.mul a.e22 b.e00)

/-- Substitution `u ↦ ω u`: the coefficient of `uⁱ vʲ` is multiplied by `ωⁱ`. -/
def twistU (a : KV) : KV :=
  ⟨a.e00, a.e01, a.e02, ZW.mulW a.e10, ZW.mulW a.e11, ZW.mulW a.e12,
    ZW.mulW (ZW.mulW a.e20), ZW.mulW (ZW.mulW a.e21), ZW.mulW (ZW.mulW a.e22)⟩

/-- Substitution `v ↦ ω v`: the coefficient of `uⁱ vʲ` is multiplied by `ωʲ`. -/
def twistV (a : KV) : KV :=
  ⟨a.e00, ZW.mulW a.e01, ZW.mulW (ZW.mulW a.e02), a.e10, ZW.mulW a.e11,
    ZW.mulW (ZW.mulW a.e12), a.e20, ZW.mulW a.e21, ZW.mulW (ZW.mulW a.e22)⟩

/-- All nine coefficients vanish. -/
def isZero (a : KV) : Bool :=
  a.e00.isZero && a.e01.isZero && a.e02.isZero && a.e10.isZero && a.e11.isZero &&
    a.e12.isZero && a.e20.isZero && a.e21.isZero && a.e22.isZero

variable {S : Type*} [CommRing S]

/-- Evaluation at `ω := w`, `c := x`, and the two cube roots `u`, `v`. -/
def eval (w x u v : S) (a : KV) : S :=
  a.e00.eval w x + a.e01.eval w x * v + a.e02.eval w x * v ^ 2 +
    a.e10.eval w x * u + a.e11.eval w x * u * v + a.e12.eval w x * u * v ^ 2 +
    a.e20.eval w x * u ^ 2 + a.e21.eval w x * u ^ 2 * v + a.e22.eval w x * u ^ 2 * v ^ 2

theorem mul_aux {S : Type*} [CommRing S]
    (A00 A01 A02 A10 A11 A12 A20 A21 A22 B00 B01 B02 B10 B11 B12 B20 B21 B22 Ku Kv u v : S)
    (hu : u ^ 3 = Ku) (hv : v ^ 3 = Kv) :
    (A00 * 1 * 1 + A01 * 1 * v + A02 * 1 * v ^ 2 + A10 * u * 1 + A11 * u * v + A12 * u * v ^ 2 + A20 * u ^ 2 * 1 + A21 * u ^ 2 * v + A22 * u ^ 2 * v ^ 2) * (B00 * 1 * 1 + B01 * 1 * v + B02 * 1 * v ^ 2 + B10 * u * 1 + B11 * u * v + B12 * u * v ^ 2 + B20 * u ^ 2 * 1 + B21 * u ^ 2 * v + B22 * u ^ 2 * v ^ 2) =
      A00 * B00 * 1 * 1 + A00 * B01 * 1 * v + A00 * B02 * 1 * v ^ 2 + A00 * B10 * u * 1 + A00 * B11 * u * v + A00 * B12 * u * v ^ 2 + A00 * B20 * u ^ 2 * 1 + A00 * B21 * u ^ 2 * v + A00 * B22 * u ^ 2 * v ^ 2 + A01 * B00 * 1 * v + A01 * B01 * 1 * v ^ 2 + A01 * B02 * Kv * 1 * 1 + A01 * B10 * u * v + A01 * B11 * u * v ^ 2 + A01 * B12 * Kv * u * 1 + A01 * B20 * u ^ 2 * v + A01 * B21 * u ^ 2 * v ^ 2 + A01 * B22 * Kv * u ^ 2 * 1 + A02 * B00 * 1 * v ^ 2 + A02 * B01 * Kv * 1 * 1 + A02 * B02 * Kv * 1 * v + A02 * B10 * u * v ^ 2 + A02 * B11 * Kv * u * 1 + A02 * B12 * Kv * u * v + A02 * B20 * u ^ 2 * v ^ 2 + A02 * B21 * Kv * u ^ 2 * 1 + A02 * B22 * Kv * u ^ 2 * v + A10 * B00 * u * 1 + A10 * B01 * u * v + A10 * B02 * u * v ^ 2 + A10 * B10 * u ^ 2 * 1 + A10 * B11 * u ^ 2 * v + A10 * B12 * u ^ 2 * v ^ 2 + A10 * B20 * Ku * 1 * 1 + A10 * B21 * Ku * 1 * v + A10 * B22 * Ku * 1 * v ^ 2 + A11 * B00 * u * v + A11 * B01 * u * v ^ 2 + A11 * B02 * Kv * u * 1 + A11 * B10 * u ^ 2 * v + A11 * B11 * u ^ 2 * v ^ 2 + A11 * B12 * Kv * u ^ 2 * 1 + A11 * B20 * Ku * 1 * v + A11 * B21 * Ku * 1 * v ^ 2 + A11 * B22 * Ku * Kv * 1 * 1 + A12 * B00 * u * v ^ 2 + A12 * B01 * Kv * u * 1 + A12 * B02 * Kv * u * v + A12 * B10 * u ^ 2 * v ^ 2 + A12 * B11 * Kv * u ^ 2 * 1 + A12 * B12 * Kv * u ^ 2 * v + A12 * B20 * Ku * 1 * v ^ 2 + A12 * B21 * Ku * Kv * 1 * 1 + A12 * B22 * Ku * Kv * 1 * v + A20 * B00 * u ^ 2 * 1 + A20 * B01 * u ^ 2 * v + A20 * B02 * u ^ 2 * v ^ 2 + A20 * B10 * Ku * 1 * 1 + A20 * B11 * Ku * 1 * v + A20 * B12 * Ku * 1 * v ^ 2 + A20 * B20 * Ku * u * 1 + A20 * B21 * Ku * u * v + A20 * B22 * Ku * u * v ^ 2 + A21 * B00 * u ^ 2 * v + A21 * B01 * u ^ 2 * v ^ 2 + A21 * B02 * Kv * u ^ 2 * 1 + A21 * B10 * Ku * 1 * v + A21 * B11 * Ku * 1 * v ^ 2 + A21 * B12 * Ku * Kv * 1 * 1 + A21 * B20 * Ku * u * v + A21 * B21 * Ku * u * v ^ 2 + A21 * B22 * Ku * Kv * u * 1 + A22 * B00 * u ^ 2 * v ^ 2 + A22 * B01 * Kv * u ^ 2 * 1 + A22 * B02 * Kv * u ^ 2 * v + A22 * B10 * Ku * 1 * v ^ 2 + A22 * B11 * Ku * Kv * 1 * 1 + A22 * B12 * Ku * Kv * 1 * v + A22 * B20 * Ku * u * v ^ 2 + A22 * B21 * Ku * Kv * u * 1 + A22 * B22 * Ku * Kv * u * v := by
  linear_combination (A10 * B20 * 1 * 1 + A10 * B21 * 1 * v + A10 * B22 * 1 * v ^ 2 + A11 * B20 * 1 * v + A11 * B21 * 1 * v ^ 2 + A11 * B22 * 1 * v ^ 3 + A12 * B20 * 1 * v ^ 2 + A12 * B21 * 1 * v ^ 3 + A12 * B22 * 1 * v ^ 4 + A20 * B10 * 1 * 1 + A20 * B11 * 1 * v + A20 * B12 * 1 * v ^ 2 + A20 * B20 * u * 1 + A20 * B21 * u * v + A20 * B22 * u * v ^ 2 + A21 * B10 * 1 * v + A21 * B11 * 1 * v ^ 2 + A21 * B12 * 1 * v ^ 3 + A21 * B20 * u * v + A21 * B21 * u * v ^ 2 + A21 * B22 * u * v ^ 3 + A22 * B10 * 1 * v ^ 2 + A22 * B11 * 1 * v ^ 3 + A22 * B12 * 1 * v ^ 4 + A22 * B20 * u * v ^ 2 + A22 * B21 * u * v ^ 3 + A22 * B22 * u * v ^ 4) * hu + (A01 * B02 * 1 * 1 + A01 * B12 * u * 1 + A01 * B22 * u ^ 2 * 1 + A02 * B01 * 1 * 1 + A02 * B02 * 1 * v + A02 * B11 * u * 1 + A02 * B12 * u * v + A02 * B21 * u ^ 2 * 1 + A02 * B22 * u ^ 2 * v + A11 * B02 * u * 1 + A11 * B12 * u ^ 2 * 1 + A11 * B22 * Ku * 1 * 1 + A12 * B01 * u * 1 + A12 * B02 * u * v + A12 * B11 * u ^ 2 * 1 + A12 * B12 * u ^ 2 * v + A12 * B21 * Ku * 1 * 1 + A12 * B22 * Ku * 1 * v + A21 * B02 * u ^ 2 * 1 + A21 * B12 * Ku * 1 * 1 + A21 * B22 * Ku * u * 1 + A22 * B01 * u ^ 2 * 1 + A22 * B02 * u ^ 2 * v + A22 * B11 * Ku * 1 * 1 + A22 * B12 * Ku * 1 * v + A22 * B21 * Ku * u * 1 + A22 * B22 * Ku * u * v) * hv

theorem eval_ofZW (w x u v : S) (a : ZW) : (ofZW a).eval w x u v = a.eval w x := by
  simp [eval, ofZW]

theorem eval_add (w x u v : S) (a b : KV) :
    (add a b).eval w x u v = a.eval w x u v + b.eval w x u v := by
  simp only [eval, add, ZW.eval_add]
  ring

theorem eval_neg (w x u v : S) (a : KV) : (neg a).eval w x u v = -a.eval w x u v := by
  simp only [eval, neg, ZW.eval_neg]
  ring

theorem eval_sub (w x u v : S) (a b : KV) :
    (sub a b).eval w x u v = a.eval w x u v - b.eval w x u v := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_mul {w x u v : S} {ku kv : ZW} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = ku.eval w x) (hv : v ^ 3 = kv.eval w x) (a b : KV) :
    (mul ku kv a b).eval w x u v = a.eval w x u v * b.eval w x u v := by
  simp only [eval, mul, ZW.eval_add, ZW.eval_mul x hw]
  linear_combination (-1 : S) * mul_aux (a.e00.eval w x) (a.e01.eval w x) (a.e02.eval w x)
    (a.e10.eval w x) (a.e11.eval w x) (a.e12.eval w x) (a.e20.eval w x) (a.e21.eval w x)
    (a.e22.eval w x) (b.e00.eval w x) (b.e01.eval w x) (b.e02.eval w x) (b.e10.eval w x)
    (b.e11.eval w x) (b.e12.eval w x) (b.e20.eval w x) (b.e21.eval w x) (b.e22.eval w x)
    (ku.eval w x) (kv.eval w x) u v hu hv

theorem eval_twistU {w : S} (x u v : S) (hw : w ^ 2 + w + 1 = 0) (a : KV) :
    (twistU a).eval w x u v = a.eval w x (w * u) v := by
  simp only [eval, twistU, ZW.eval_mulW x hw]
  ring

theorem eval_twistV {w : S} (x u v : S) (hw : w ^ 2 + w + 1 = 0) (a : KV) :
    (twistV a).eval w x u v = a.eval w x u (w * v) := by
  simp only [eval, twistV, ZW.eval_mulW x hw]
  ring

theorem eval_eq_zero_of_isZero (w x u v : S) (a : KV) (h : isZero a = true) :
    a.eval w x u v = 0 := by
  simp only [isZero, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := h
  simp [eval, ZW.eval_eq_zero_of_isZero w x _ h00, ZW.eval_eq_zero_of_isZero w x _ h01,
    ZW.eval_eq_zero_of_isZero w x _ h02, ZW.eval_eq_zero_of_isZero w x _ h10,
    ZW.eval_eq_zero_of_isZero w x _ h11, ZW.eval_eq_zero_of_isZero w x _ h12,
    ZW.eval_eq_zero_of_isZero w x _ h20, ZW.eval_eq_zero_of_isZero w x _ h21,
    ZW.eval_eq_zero_of_isZero w x _ h22]

theorem eval_map {S' : Type*} [CommRing S'] (f : S →+* S') (w x u v : S) (a : KV) :
    f (a.eval w x u v) = a.eval (f w) (f x) (f u) (f v) := by
  simp [eval, ZW.eval_map]

end

end KV

end KummerNormalForm
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.KummerNormalForm.KV.eval_mul
#print axioms VasiuICM.KummerNormalForm.KV.eval_eq_zero_of_isZero
