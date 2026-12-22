/-
Compatibility for the Mathlib v4.31.0 upgrade (2026-12-22).

Mathlib v4.28.0 had `AdjoinRoot.liftHom` and its lemmas as deprecated aliases of
`AdjoinRoot.liftAlgHom`; Mathlib v4.31.0 removed them. These are the v4.28.0 definitions,
copied unchanged (without the deprecation attributes), so the repo's statements stay the same.
Source: Mathlib v4.28.0, `Mathlib/RingTheory/AdjoinRoot.lean`, section `deprecated`.
-/
import Mathlib.RingTheory.AdjoinRoot

open scoped Polynomial
open Polynomial

namespace AdjoinRoot

variable {R S : Type*} [CommRing R] [CommRing S] (f : R[X]) [Algebra R S]

/-- Produce an algebra homomorphism `AdjoinRoot f →ₐ[R] S` sending `root f` to
a root of `f` in `S`. -/
noncomputable def liftHom (x : S) (hfx : aeval x f = 0) : AdjoinRoot f →ₐ[R] S :=
  liftAlgHom _ _ x hfx

theorem coe_liftHom (x : S) (hfx : aeval x f = 0) :
    (liftHom f x hfx : AdjoinRoot f →+* S) = lift (algebraMap R S) x hfx :=
  rfl

theorem liftHom_eq_algHom (ϕ : AdjoinRoot f →ₐ[R] S) :
    liftHom f (ϕ (root f)) (aeval_algHom_eq_zero f ϕ) = ϕ := liftAlgHom_eq_algHom ..

variable {a : S} (hfx : aeval a f = 0)

theorem liftHom_mk {g : R[X]} : liftAlgHom f _ a hfx (mk f g) = aeval a g := by
  rw [liftAlgHom_mk]; rfl

theorem liftHom_root : liftHom f a hfx (root f) = a :=
  lift_root hfx

theorem liftHom_of {x : R} : liftHom f a hfx (of f x) = algebraMap _ _ x :=
  lift_of hfx

end AdjoinRoot
