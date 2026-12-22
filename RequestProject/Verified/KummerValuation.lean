import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The local Kummer valuation argument of Vasiu §6.8.1 (`Va2_2003`)

This file formalizes the *arithmetic heart* of Vasiu, "Integral canonical models
of Shimura varieties of preabelian type", `Va2_2003.tex`, Lemma **6.8.1** (and
the remark following it, which reduces the general tame solvable cover to Kummer
extensions).

## The source argument (Va2 §6.8.1)

Vasiu shows that a degree-`2` (more generally, prime degree `ℓ`, degree prime to
`p`) cover of `Spec(R[1/p])` whose normalization admits a `V₀`-valued point
cannot be ramified along the special fibre.  Concretely, the cover is given by a
Kummer equation
`zᵏ = z^ℓ = u·π^a`   with `u` a unit and `0 ≤ a < ℓ`,
and Vasiu's key sentence is:

> "As `R₁` is not an étale cover of `R`, we deduce that we can assume that
> `z = p·z₁`, with `z₁` a unit of `R`.  So we can not have surjections
> `Spec(R₁) ↠ V₀`."

Equivalently: **a `V₀`-valued (DVR-valued) root of `z^ℓ = u·π^a` forces `a = 0`**
(no genuine ramification).  A surjection `R₁ ↠ V₀` is exactly the datum of a root
`b ∈ V₀` of the Kummer equation, so the ruled-out situation `0 < a < ℓ` is
precisely the assertion below.

## What is proved here (all over a concrete DVR)

* `kummer_addVal_relation` — the valuation identity `ℓ · v(b) = a`.
* `kummer_specialization_forces_exponent_zero` — the core theorem: a DVR-valued
  solution of `b^ℓ = u·π^a` with `u` a unit and `0 ≤ a < ℓ` forces `a = 0`.
* `no_dvr_root_of_pos_exponent` — its contrapositive: for `0 < a < ℓ` there is no
  DVR-valued root (no surjection `R₁ ↠ V₀`).
* `no_sqrt_unit_mul_uniformizer` — the quadratic test case `b² = u·π` (Vasiu's
  simplest example): the parity obstruction `2·v(b) = 1` has no solution.
* `kummer_algebra_map_forces_exponent_zero` — the algebra-map reformulation: an
  `R`-algebra homomorphism `R[Z]/(Z^ℓ - u·π^a) → R` forces `a = 0`.

Everything is over `IsDiscreteValuationRing R` and uses Mathlib's genuine
additive valuation `IsDiscreteValuationRing.addVal`; no ramification condition is
posited by fiat.

## Relation to the previously identified gap

This directly supplies the implication that the earlier scaffold left as the
question-begging hypothesis `LiftsToCover x → UnramifiedAt x`.  Here the passage
"a DVR-valued lift ⇒ unramified (`a = 0`)" is *proved*, not assumed.
-/

open IsDiscreteValuationRing Polynomial

namespace VasiuICM.Verified

section Core

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **Valuation arithmetic layer (Va2 §6.8.1, step 1–4).**

The Kummer equation `b^ℓ = u·π^a` with `u` a unit and `π` a uniformizer forces
the valuation identity `ℓ · v(b) = a` in `ℕ∞`, where `v = addVal R` is the
normalized additive valuation of the DVR.

Proof: `v(b^ℓ) = ℓ · v(b)` (`addVal_pow`), while `v(u·π^a) = a` since a unit has
valuation `0` and `v(π) = 1` (`addVal_def'`). -/
theorem kummer_addVal_relation {π u b : R} (hπ : Irreducible π) (hu : IsUnit u)
    {ℓ a : ℕ} (hb : b ^ ℓ = u * π ^ a) :
    ℓ • addVal R b = (a : ℕ∞) := by
  have key : addVal R (b ^ ℓ) = (a : ℕ∞) := by
    rw [hb, ← hu.unit_spec, addVal_def' hu.unit hπ a]
  rwa [addVal_pow] at key

/-- **Restricted formalization of Vasiu, Va2 §6.8.1 (core valuation step).**

A DVR-valued solution of `b^ℓ = u·π^a`, with `u` a unit, `π` a uniformizer, and
`0 ≤ a < ℓ` (with `ℓ > 0`), forces `a = 0`.

Mathematical statement being formalized: `v(b^ℓ) = v(u) + a·v(π)`, so
`ℓ·v(b) = a`; since `v(b) ∈ ℤ≥0` this gives `ℓ ∣ a`, whence `0 ≤ a < ℓ` yields
`a = 0`.

Simplification relative to Vasiu: the root `b` is taken in the DVR `R` itself
(a `V₀`-valued point / surjection `R₁ ↠ V₀`), and the base ring is an abstract
`IsDiscreteValuationRing`, so no formal power series ring or normalization is
used at this layer.

Omitted global steps: the existence of the Kummer presentation of the
normalization and the global purity argument are *not* addressed here — this
verifies the local valuation step only.

This addresses the previously identified gap: it *proves* the implication
"DVR-valued lift ⇒ `a = 0`" that the earlier scaffold assumed as
`LiftsToCover x → UnramifiedAt x`. -/
theorem kummer_specialization_forces_exponent_zero {π u b : R}
    (hπ : Irreducible π) (hu : IsUnit u) {ℓ a : ℕ} (hℓ : 0 < ℓ)
    (hb : b ^ ℓ = u * π ^ a) (halt : a < ℓ) :
    a = 0 := by
  have hbne : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne'] at hb
    exact (mul_ne_zero hu.ne_zero (pow_ne_zero _ hπ.ne_zero)) hb.symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, addVal R b = (n : ℕ∞) := by
    rcases h : addVal R b with _ | n
    · exact absurd (addVal_eq_top_iff.mp h) hbne
    · exact ⟨n, rfl⟩
  have key := kummer_addVal_relation hπ hu hb
  rw [hn, nsmul_eq_mul] at key
  have hℓn : ℓ * n = a := by exact_mod_cast key
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · rw [hn0, Nat.mul_zero] at hℓn; omega
  · exfalso
    have : ℓ ≤ ℓ * n := Nat.le_mul_of_pos_right ℓ hn0
    omega

/-- **Contrapositive of Va2 §6.8.1 — no DVR-valued root for a genuine exponent.**

For a unit `u`, a uniformizer `π`, and `0 < a < ℓ`, the Kummer equation
`b^ℓ = u·π^a` has *no* solution `b` in the DVR.  This is Vasiu's "we can not have
surjections `Spec(R₁) ↠ V₀`": a DVR-valued point of the cover would be such a
root, so its non-existence is exactly the ramification of the cover. -/
theorem no_dvr_root_of_pos_exponent {π u : R} (hπ : Irreducible π) (hu : IsUnit u)
    {ℓ a : ℕ} (hℓ : 0 < ℓ) (ha0 : 0 < a) (halt : a < ℓ) :
    ¬ ∃ b : R, b ^ ℓ = u * π ^ a := by
  rintro ⟨b, hb⟩
  have := kummer_specialization_forces_exponent_zero hπ hu hℓ hb halt
  omega

/-- **Quadratic test case — Vasiu's simplest example (Va2 §6.8.1).**

There is no `b` in the DVR with `b² = u·π` (`u` a unit, `π` a uniformizer):
this is the degree-`2` Kummer cover `z² = u·p` that §6.8.1 rules out.  The
obstruction is the parity contradiction `2·v(b) = 1`, exposed by the valuation
identity `kummer_addVal_relation`.

Mathematically this is `no_dvr_root_of_pos_exponent` at `ℓ = 2`, `a = 1`; it is
recorded separately as a small executable check of the valuation infrastructure. -/
theorem no_sqrt_unit_mul_uniformizer {π u : R} (hπ : Irreducible π) (hu : IsUnit u) :
    ¬ ∃ b : R, b ^ 2 = u * π := by
  have h : ¬ ∃ b : R, b ^ 2 = u * π ^ 1 :=
    no_dvr_root_of_pos_exponent hπ hu (by norm_num) (by norm_num) (by norm_num)
  simpa using! h

end Core

section AlgebraMap

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **The Kummer polynomial `f(Z) = Z^ℓ - u·π^a` (Va2 §6.8.1).**

Its quotient ring `R[Z]/(f)` is the local Kummer algebra `B` of the source; an
`R`-algebra map `B → R` is exactly a `V₀`-valued point of the cover. -/
noncomputable def kummerPoly (u π : R) (ℓ a : ℕ) : R[X] :=
  X ^ ℓ - C (u * π ^ a)

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- An `R`-algebra map out of `R[Z]/(kummerPoly u π ℓ a)` determines a root of
the Kummer equation: its value `b` on the class of `Z` satisfies `b^ℓ = u·π^a`.
This is the universal property of the polynomial quotient, specialized to the
Kummer polynomial. -/
theorem root_of_algHom (u π : R) (ℓ a : ℕ)
    (φ : AdjoinRoot (kummerPoly u π ℓ a) →ₐ[R] R) :
    (φ (AdjoinRoot.root (kummerPoly u π ℓ a))) ^ ℓ = u * π ^ a := by
  have hroot : aeval (AdjoinRoot.root (kummerPoly u π ℓ a)) (kummerPoly u π ℓ a) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h1 : aeval (φ (AdjoinRoot.root (kummerPoly u π ℓ a))) (kummerPoly u π ℓ a) = 0 := by
    rw [aeval_algHom_apply, hroot, map_zero]
  simp only [kummerPoly, map_sub, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_self_apply] at h1 ⊢
  linear_combination h1

/-- **Algebra-map reformulation of Vasiu, Va2 §6.8.1.**

If there is an `R`-algebra homomorphism from the local Kummer algebra
`B = R[Z]/(Z^ℓ - u·π^a)` to the DVR `R` (a `V₀`-valued point of the cover), and
`0 ≤ a < ℓ` (with `ℓ > 0`), then `a = 0`.

This is the precise formal analogue of Vasiu's assertion that a `V₀`-valued lift
rules out an equation `z^ℓ = u·p^a` with `0 < a < ℓ`.  It is obtained from the
universal property (`root_of_algHom`) followed by the valuation theorem
(`kummer_specialization_forces_exponent_zero`).

Simplification relative to Vasiu: `B` is the honest polynomial quotient rather
than the normalization of a formal power series ring; the geometric extraction of
this quotient from the actual cover is not addressed here. -/
theorem kummer_algebra_map_forces_exponent_zero {π u : R}
    (hπ : Irreducible π) (hu : IsUnit u) {ℓ a : ℕ} (hℓ : 0 < ℓ) (halt : a < ℓ)
    (φ : AdjoinRoot (kummerPoly u π ℓ a) →ₐ[R] R) :
    a = 0 :=
  kummer_specialization_forces_exponent_zero hπ hu hℓ (root_of_algHom u π ℓ a φ) halt

end AlgebraMap

end VasiuICM.Verified
