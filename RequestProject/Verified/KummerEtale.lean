import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# The tame Kummer algebra `R[Z]/(Z^ℓ - u)` is finite étale (Priority D)

This file formalizes the last local step of Vasiu `Va2_2003.tex` §6.8.1: once the
ramification exponent vanishes (`a = 0`), the local Kummer algebra
`B = R[Z]/(Z^ℓ - u)` with `u` a unit is *finite étale* over `R`, provided the
degree `ℓ` is invertible in `R` (the tame / prime-to-`p` hypothesis).

## Mathematical content

For `f(Z) = Z^ℓ - u`, the derivative is `f'(Z) = ℓ·Z^{ℓ-1}`.  In `B` the class
of `Z` is a unit (since `Z^ℓ = u` is a unit), and `ℓ` is a unit by hypothesis,
so `f'(Z)` is a unit in `B`.  Concretely there is a Bézout identity
`Z·f'(Z) - ℓ·f(Z) = ℓ·u`, giving `f'·((ℓu)⁻¹ Z) + f·(-(ℓu)⁻¹ ℓ) = 1`, i.e.
`1 ∈ (f, f')`.  Hence `f` and its derivative generate the unit ideal, so
`AdjoinRoot f` is standard étale (Mathlib's `StandardEtalePair`), whence
`Algebra.Etale R (AdjoinRoot f)`.

The tame hypothesis `IsUnit (ℓ : R)` is the algebraic form of `ℓ ≠ p`:
primality of `ℓ` alone does not make it invertible in a `p`-adic DVR.
-/

open Polynomial

namespace VasiuICM.Verified

/-- **Priority D — the exponent-zero Kummer algebra is finite étale.**

Let `R` be a commutative ring, `u ∈ R` a unit, `ℓ > 0`, and suppose `ℓ` is a
unit in `R` (the tame / prime-to-`p` hypothesis).  Then the Kummer algebra
`B = R[Z]/(Z^ℓ - u) = AdjoinRoot (X^ℓ - C u)` is finite étale over `R`.

This formalizes the final local step of Vasiu `Va2_2003.tex` §6.8.1: after the
ramification exponent vanishes the residual cover is finite étale.  The proof
exhibits the Bézout identity between `f = X^ℓ - C u` and `f' = ℓ X^{ℓ-1}`
witnessing that `AdjoinRoot f` is standard étale (Mathlib's `StandardEtalePair`,
with localizing element `g = 1`), then transports étaleness along the algebra
isomorphism `P.Ring ≃ₐ[R] AdjoinRoot f`. -/
theorem kummerAlgebra_isEtale_of_exponent_zero
    {R : Type*} [CommRing R]
    {u : R} (hu : IsUnit u)
    {ℓ : ℕ} (hℓpos : 0 < ℓ) (hℓunit : IsUnit (ℓ : R)) :
    Algebra.Etale R (AdjoinRoot (X ^ ℓ - C u)) := by
  -- The standard étale pair `P` with `f = X^ℓ - C u` and localizing element `g = 1`.
  set P : StandardEtalePair R := {
    f := X ^ ℓ - C u
    monic_f := Polynomial.monic_X_pow_sub_C _ hℓpos.ne'
    g := 1
    cond := by
      -- Bézout identity `f' · (C w · X) + f · (-(C w · C ℓ)) = 1`, where `w = (ℓu)⁻¹`.
      obtain ⟨w, hw⟩ : ∃ w : R, (ℓ : R) * u * w = 1 :=
        IsUnit.exists_right_inv (hℓunit.mul hu)
      refine ⟨Polynomial.C w * Polynomial.X, -Polynomial.C w * Polynomial.C (ℓ : R), 1, ?_⟩
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero]
      have hxℓ : (X : R[X]) ^ (ℓ - 1) * X = X ^ ℓ := by
        rw [← pow_succ, Nat.sub_add_cancel hℓpos]
      have hCw : (C (ℓ : R)) * C u * C w = 1 := by
        rw [← map_mul, ← map_mul, hw, map_one]
      linear_combination (C (ℓ : R) * C w) * hxℓ + hCw
  }
  -- `root` is a `HasMap` point (a root of `f`; `g = 1` is trivially a unit).
  have hHasMapRoot : P.HasMap (AdjoinRoot.root P.f) := by
    refine ⟨by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self], ?_⟩
    show IsUnit (aeval (AdjoinRoot.root P.f) (1 : R[X]))
    simp
  -- The two mutually inverse `R`-algebra maps between `P.Ring` and `AdjoinRoot f`.
  let fromP : P.Ring →ₐ[R] AdjoinRoot P.f := P.lift (AdjoinRoot.root P.f) hHasMapRoot
  let toP : AdjoinRoot P.f →ₐ[R] P.Ring :=
    AdjoinRoot.liftAlgHom P.f (Algebra.ofId R P.Ring) P.X (by
      simpa [aeval_def, Algebra.ofId] using! P.hasMap_X.1)
  have e : P.Ring ≃ₐ[R] AdjoinRoot P.f := by
    refine AlgEquiv.ofAlgHom fromP toP ?_ ?_
    · apply AdjoinRoot.algHom_ext
      show fromP (toP (AdjoinRoot.root P.f)) = AdjoinRoot.root P.f
      simp only [toP, AdjoinRoot.liftAlgHom_root, fromP, StandardEtalePair.lift_X]
    · apply P.hom_ext
      show toP (fromP P.X) = P.X
      simp only [fromP, StandardEtalePair.lift_X, toP, AdjoinRoot.liftAlgHom_root]
  exact Algebra.Etale.of_equiv e

end VasiuICM.Verified