import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Int.Cast.Lemmas

/-!
# A generic verified normal-form engine for towers of monic extensions

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  `KummerNormalForm` checks identities in one
fixed ring `ℤ[ω][c][u, v]/(…)`.  The uniform trisection step needs several free variables and
several relations, so this module makes the construction generic:

* `Ops B`: computable ring operations on a representation type, with `Sound o ev` saying that an
  evaluation `ev : B → S` into a commutative ring is a homomorphism for them and that `isZero`
  is correct;
* `polyOps o`: polynomials in one new variable over `B` (coefficient lists), sound for Horner
  evaluation at any `x : S` (`polySound`);
* `extOps o d rel`: the quotient by a monic relation `z^d = rel(z)`; multiplication reduces
  high powers.  It is sound for evaluation at any `z` with `z^d = rel(z)` (`extSound`).  The
  reduction need not reach a normal form: soundness only uses that each step preserves value,
  so an incomplete reduction can only make a check fail, never make it unsound.

All operations are written with `List.rec`, so identities are checked by kernel evaluation
(`decide +kernel`) and transported by `Sound.isZero`.
-/

namespace VasiuICM
namespace PolyNormalForm

universe u

/-- Computable ring operations on a representation type. -/
structure Ops (B : Type) where
  add : B → B → B
  mul : B → B → B
  neg : B → B
  zero : B
  ofInt : Int → B
  isZero : B → Bool

/-- `ev` is a homomorphism for `o`, and `o.isZero` is sound. -/
structure Sound {B : Type} (o : Ops B) {S : Type u} [CommRing S] (ev : B → S) : Prop where
  add : ∀ a b, ev (o.add a b) = ev a + ev b
  mul : ∀ a b, ev (o.mul a b) = ev a * ev b
  neg : ∀ a, ev (o.neg a) = -ev a
  zero : ev o.zero = 0
  ofInt : ∀ n : Int, ev (o.ofInt n) = n
  isZero : ∀ a, o.isZero a = true → ev a = 0

/-- Integer arithmetic. -/
def intOps : Ops Int := ⟨(· + ·), (· * ·), Neg.neg, 0, id, fun a => a == 0⟩

theorem intSound (S : Type u) [CommRing S] : Sound intOps (Int.cast : Int → S) where
  add a b := Int.cast_add a b
  mul a b := Int.cast_mul a b
  neg a := Int.cast_neg a
  zero := Int.cast_zero
  ofInt _ := rfl
  isZero a h := by simp only [intOps, beq_iff_eq] at h; simp [h]

variable {B : Type} (o : Ops B)

/-! ## Polynomials over `B` -/

/-- Sum of coefficient lists. -/
noncomputable def padd (p : List B) : List B → List B :=
  List.rec (motive := fun _ => List B → List B) (fun q => q)
    (fun a _ ih q => List.casesOn (motive := fun _ => List B) q (a :: ih [])
      (fun b q' => o.add a b :: ih q')) p

/-- Negation. -/
noncomputable def pneg (p : List B) : List B := List.rec [] (fun a _ ih => o.neg a :: ih) p

/-- Scalar multiple. -/
noncomputable def psmul (a : B) (q : List B) : List B :=
  List.rec [] (fun b _ ih => o.mul a b :: ih) q

/-- Product. -/
noncomputable def pmul (p q : List B) : List B :=
  List.rec [] (fun a _ ih => padd o (psmul o a q) (o.zero :: ih)) p

/-- All coefficients vanish. -/
noncomputable def pisZero (p : List B) : Bool := List.rec true (fun a _ ih => o.isZero a && ih) p

/-- Polynomial arithmetic over `o`. -/
noncomputable def polyOps : Ops (List B) :=
  ⟨padd o, pmul o, pneg o, [], fun n => [o.ofInt n], pisZero o⟩

variable {S : Type u} [CommRing S]

/-- Horner evaluation at `x`. -/
def peval (ev : B → S) (x : S) : List B → S
  | [] => 0
  | a :: p => ev a + x * peval ev x p

@[simp] theorem peval_nil (ev : B → S) (x : S) : peval ev x [] = 0 := rfl
@[simp] theorem peval_cons (ev : B → S) (x : S) (a : B) (p : List B) :
    peval ev x (a :: p) = ev a + x * peval ev x p := rfl

variable {o} {ev : B → S}

theorem peval_padd (h : Sound o ev) (x : S) :
    ∀ p q : List B, peval ev x (padd o p q) = peval ev x p + peval ev x q
  | [], q => by simp [padd]
  | a :: p, [] => by
    show ev a + x * peval ev x (padd o p []) = _
    rw [peval_padd h x p []]; simp
  | a :: p, b :: q => by
    show ev (o.add a b) + x * peval ev x (padd o p q) = _
    rw [peval_padd h x p q, h.add]; simp only [peval_cons]; ring

theorem peval_pneg (h : Sound o ev) (x : S) : ∀ p : List B, peval ev x (pneg o p) = -peval ev x p
  | [] => by simp [pneg]
  | a :: p => by
    show ev (o.neg a) + x * peval ev x (pneg o p) = _
    rw [peval_pneg h x p, h.neg]; simp only [peval_cons]; ring

theorem peval_psmul (h : Sound o ev) (x : S) (a : B) :
    ∀ q : List B, peval ev x (psmul o a q) = ev a * peval ev x q
  | [] => by simp [psmul]
  | b :: q => by
    show ev (o.mul a b) + x * peval ev x (psmul o a q) = _
    rw [peval_psmul h x a q, h.mul]; simp only [peval_cons]; ring

theorem peval_pmul (h : Sound o ev) (x : S) :
    ∀ p q : List B, peval ev x (pmul o p q) = peval ev x p * peval ev x q
  | [], q => by simp [pmul]
  | a :: p, q => by
    show peval ev x (padd o (psmul o a q) (o.zero :: pmul o p q)) = _
    rw [peval_padd h x, peval_psmul h x, peval_cons, h.zero, peval_pmul h x p q]
    simp only [peval_cons]; ring

theorem peval_of_pisZero (h : Sound o ev) (x : S) :
    ∀ p : List B, pisZero o p = true → peval ev x p = 0
  | [], _ => rfl
  | a :: p, hp => by
    have hp' : o.isZero a = true ∧ pisZero o p = true := by
      simpa [pisZero] using! hp
    simp [h.isZero a hp'.1, peval_of_pisZero h x p hp'.2]

/-- **Polynomials over a sound base are sound** for evaluation at any `x`. -/
theorem polySound (h : Sound o ev) (x : S) : Sound (polyOps o) (peval ev x) where
  add := peval_padd h x
  mul := peval_pmul h x
  neg := peval_pneg h x
  zero := rfl
  ofInt n := by simp [polyOps, h.ofInt]
  isZero := peval_of_pisZero h x

/-! ## Quotient by a monic relation `z^d = rel(z)` -/

/-- First `d` coefficients. -/
noncomputable def ptake (d : Nat) (p : List B) : List B :=
  Nat.rec (motive := fun _ => List B → List B) (fun _ => [])
    (fun _ ih q => List.casesOn (motive := fun _ => List B) q [] (fun a q' => a :: ih q')) d p

/-- All but the first `d` coefficients. -/
noncomputable def pdrop (d : Nat) (p : List B) : List B :=
  Nat.rec (motive := fun _ => List B → List B) (fun q => q)
    (fun _ ih q => List.casesOn (motive := fun _ => List B) q [] (fun _ q' => ih q')) d p

theorem peval_take_drop (h : Sound o ev) (x : S) :
    ∀ (d : Nat) (p : List B),
      peval ev x p = peval ev x (ptake d p) + x ^ d * peval ev x (pdrop d p)
  | 0, p => by simp [ptake, pdrop]
  | d + 1, [] => by simp [ptake, pdrop]
  | d + 1, a :: p => by
    show _ = peval ev x (a :: ptake d p) + x ^ (d + 1) * peval ev x (pdrop d p)
    rw [peval_cons, peval_cons, peval_take_drop h x d p]; ring

/-- One reduction step `lo + z^d hi ↦ lo + rel · hi`. -/
noncomputable def redStep (o : Ops B) (d : Nat) (rel p : List B) : List B :=
  padd o (ptake d p) (pmul o rel (pdrop d p))

/-- Reduce, using the length of `fuel` as the number of steps. -/
noncomputable def reduce (o : Ops B) (d : Nat) (rel : List B) (fuel p : List B) : List B :=
  List.rec (motive := fun _ => List B → List B) (fun q => q)
    (fun _ _ ih q => ih (redStep o d rel q)) fuel p

theorem peval_redStep (h : Sound o ev) {z : S} {d : Nat} {rel : List B}
    (hz : z ^ d = peval ev z rel) (p : List B) :
    peval ev z (redStep o d rel p) = peval ev z p := by
  rw [redStep, peval_padd h, peval_pmul h, ← hz, peval_take_drop h z d p]

theorem peval_reduce (h : Sound o ev) {z : S} {d : Nat} {rel : List B}
    (hz : z ^ d = peval ev z rel) :
    ∀ fuel p : List B, peval ev z (reduce o d rel fuel p) = peval ev z p
  | [], p => rfl
  | _ :: fuel, p => by
    show peval ev z (reduce o d rel fuel (redStep o d rel p)) = _
    rw [peval_reduce h hz fuel, peval_redStep h hz]

/-- Arithmetic in `B[z]/(z^d - rel(z))`. -/
noncomputable def extOps (o : Ops B) (d : Nat) (rel : List B) : Ops (List B) :=
  ⟨padd o, fun p q => let r := pmul o p q; reduce o d rel r r, pneg o, [],
    fun n => [o.ofInt n], pisZero o⟩

/-- **Quotients by monic relations are sound** for evaluation at a root of the relation. -/
theorem extSound (h : Sound o ev) {z : S} {d : Nat} {rel : List B}
    (hz : z ^ d = peval ev z rel) : Sound (extOps o d rel) (peval ev z) where
  add := peval_padd h z
  mul p q := by
    show peval ev z (reduce o d rel (pmul o p q) (pmul o p q)) = _
    rw [peval_reduce h hz, peval_pmul h]
  neg := peval_pneg h z
  zero := rfl
  ofInt n := by simp [extOps, h.ofInt]
  isZero := peval_of_pisZero h z

theorem peval_map {S' : Type u} [CommRing S'] (f : S →+* S') (ev : B → S) (x : S) :
    ∀ p : List B, f (peval ev x p) = peval (fun b => f (ev b)) (f x) p
  | [] => by simp
  | a :: p => by simp [peval_map f ev x p]

end PolyNormalForm
end VasiuICM

#print axioms VasiuICM.PolyNormalForm.extSound
