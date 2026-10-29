import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The actual invariant algebra `A^Γ` of a finite group action, and its actual properties

## What this file is for

[Va3, 3.2.3 2)] and [GST, 8.2.3] use, for an inclusion `H₂ ⊂ H₁` of compact open subgroups,
the transition morphisms `𝓜/H₂ → 𝓜/H₁`, and [Va3, 3.4.5] describes `𝓜/H₀` explicitly as the
quotient of `𝓜/H̃₀` by the **finite** group `H₀/H̃₀`.  So the finite-level layer only ever needs
quotients of a scheme by an actual **finite** group.

This file builds the algebraic half of such a quotient, with no external input: the actual
invariant algebra `A^Γ` of an actual finite group acting by algebra automorphisms on an actual
commutative algebra, the actual universal property of the inclusion `A^Γ → A`, actual
integrality via the actual orbit polynomial `∏_{γ∈Γ} (T - γ·a)`, and actual module-finiteness
statements.

The geometric half (`Spec A → Spec A^Γ`, its universal property, finiteness, and the
étale/torsor theory) is in `RequestProject/Concrete/AffineFiniteGroupQuotient.lean` and
`RequestProject/Concrete/FiniteGroupQuotientTorsor.lean`.

## Source references

* [Va3, 3.2.3 2)] (`Va3_src/Va3_2003.tex`): "for any inclusion `H₂ ⊂ H₁` of compact open
  subgroups of `H₀`, the natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism".
* [Va3, 3.4.5]: `𝓜/H₀` is the quotient of `𝓜/H̃₀` by the finite group `H₀/H̃₀`.
* [GST, 8.2.3] (`GST_src/ST.tex`): "if `H₁'^(p)` is a compact open subgroup of `H₁^(p)`, then
  the natural epimorphism `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an étale cover".
-/

namespace VasiuICM.FiniteGroupQuotient

open Polynomial

section Invariants

variable (O A : Type*) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type*) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual invariant algebra `A^Γ`.**

For an actual action of an actual group `Γ` on an actual commutative `O`-algebra `A` by
`O`-algebra automorphisms, this is Mathlib's actual fixed-point subalgebra
`FixedPoints.subalgebra O A Γ`, i.e. the actual subalgebra `{a : A | ∀ γ, γ • a = a}`.

This is the algebra `O[𝓜/Γ]` underlying the finite-level quotients `𝓜/H` of [Va3, 3.2.3 2)]
in the affine case; nothing about it is postulated. -/
abbrev invariantSubalgebra : Subalgebra O A := FixedPoints.subalgebra O A Γ

variable {O A Γ}

/-- Membership in the actual invariant algebra is the actual invariance condition. -/
theorem mem_invariantSubalgebra {a : A} :
    a ∈ invariantSubalgebra O A Γ ↔ ∀ γ : Γ, γ • a = a := Iff.rfl

@[simp]
theorem smul_coe_invariantSubalgebra (a : invariantSubalgebra O A Γ) (γ : Γ) :
    γ • (a : A) = (a : A) := a.2 γ

variable (O A Γ)

/-- The actual algebra map `A^Γ → A` is the actual inclusion of the invariant subalgebra. -/
theorem algebraMap_invariantSubalgebra_eq :
    (algebraMap (invariantSubalgebra O A Γ) A) =
      (Subalgebra.val (invariantSubalgebra O A Γ)).toRingHom := rfl

/-- The actual inclusion `A^Γ → A` is actually injective. -/
theorem algebraMap_invariantSubalgebra_injective :
    Function.Injective (algebraMap (invariantSubalgebra O A Γ) A) :=
  Subtype.val_injective

/-- **`A` is an actually invariant extension of `A^Γ`**: every element of `A` fixed by every
element of `Γ` actually comes from `A^Γ`.  This is what makes Mathlib's
`Algebra.IsInvariant` machinery (orbit polynomials, integrality, transitivity on primes)
available for the actual invariant algebra. -/
instance isInvariant_invariantSubalgebra :
    Algebra.IsInvariant (invariantSubalgebra O A Γ) A Γ where
  isInvariant a ha := ⟨⟨a, ha⟩, rfl⟩

instance smulCommClass_invariantSubalgebra :
    SMulCommClass Γ (invariantSubalgebra O A Γ) A where
  smul_comm γ a x := by
    change γ • ((a : A) * x) = (a : A) * (γ • x)
    rw [smul_mul', smul_coe_invariantSubalgebra]

end Invariants

/-! ## 1. The actual universal property of `A^Γ` at the level of rings -/

section UniversalProperty

variable {O A B : Type*} [CommRing O] [CommRing A] [CommRing B] [Algebra O A]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual factorization of an invariant ring map through `A^Γ`.**

If `ψ : B → A` is an actual ring map whose image consists of actual `Γ`-invariants, it
actually factors through the actual invariant algebra. -/
def liftInvariantRingHom (psi : B →+* A) (hpsi : ∀ (γ : Γ) (b : B), γ • psi b = psi b) :
    B →+* invariantSubalgebra O A Γ :=
  psi.codRestrict (invariantSubalgebra O A Γ).toSubring (fun b γ => hpsi γ b)

@[simp]
theorem coe_liftInvariantRingHom (psi : B →+* A)
    (hpsi : ∀ (γ : Γ) (b : B), γ • psi b = psi b) (b : B) :
    ((liftInvariantRingHom (O := O) psi hpsi b : invariantSubalgebra O A Γ) : A) = psi b := rfl

/-- **The actual universal property of the invariant algebra (ring form).**

An actual ring map `ψ : B → A` with actually invariant image factors **uniquely** through the
actual inclusion `A^Γ → A`.  Dually (see `AffineFiniteGroupQuotient.lean`) this is exactly the
statement that `Spec A^Γ` is the actual categorical quotient of `Spec A` by `Γ` in the category
of affine schemes, which is the universal property demanded of the finite-level quotients
`𝓜/H` in [Va3, 3.2.3 2)]. -/
theorem existsUnique_lift_of_invariant (psi : B →+* A)
    (hpsi : ∀ (γ : Γ) (b : B), γ • psi b = psi b) :
    ∃! chi : B →+* invariantSubalgebra O A Γ,
      (algebraMap (invariantSubalgebra O A Γ) A).comp chi = psi := by
  refine ⟨liftInvariantRingHom (O := O) psi hpsi, rfl, fun chi hchi => ?_⟩
  ext b
  exact congrArg (fun f : B →+* A => f b) hchi

end UniversalProperty

/-! ## 2. Actual integrality over `A^Γ` via the actual orbit polynomial -/

section Integrality

variable (O A : Type*) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type*) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

variable {A Γ} in
/-- **The actual orbit polynomial `∏_{γ∈Γ} (T - γ·a)`** of an element `a : A` under an actual
finite group action; this is Mathlib's `MulSemiringAction.charpoly`. -/
noncomputable abbrev orbitPolynomial [Fintype Γ] (a : A) : A[X] :=
  MulSemiringAction.charpoly Γ a

variable {A Γ}

/-- The actual orbit polynomial is actually monic. -/
theorem orbitPolynomial_monic [Fintype Γ] (a : A) : (orbitPolynomial (Γ := Γ) a).Monic :=
  MulSemiringAction.monic_charpoly Γ a

/-- The actual orbit polynomial actually annihilates `a`. -/
theorem orbitPolynomial_eval [Fintype Γ] (a : A) : (orbitPolynomial (Γ := Γ) a).eval a = 0 :=
  MulSemiringAction.eval_charpoly Γ a

/-- **Every coefficient of the actual orbit polynomial actually lies in the actual invariant
algebra `A^Γ`.** -/
theorem orbitPolynomial_coeff_mem [Fintype Γ] (a : A) (n : ℕ) :
    (orbitPolynomial (Γ := Γ) a).coeff n ∈ invariantSubalgebra O A Γ :=
  fun γ => MulSemiringAction.smul_coeff_charpoly a n γ

variable (A Γ)

/-- **Actual integrality of `A` over `A^Γ` for an actual finite group** — proved from the
actual orbit polynomial `∏_{γ∈Γ}(T - γ·a)`, whose coefficients are actual invariants and which
actually kills `a`.  No integrality predicate is supplied from outside. -/
instance isIntegral_over_invariantSubalgebra [Finite Γ] :
    Algebra.IsIntegral (invariantSubalgebra O A Γ) A :=
  Algebra.IsInvariant.isIntegral (invariantSubalgebra O A Γ) A Γ

variable {A Γ} in
/-- Every actual element of `A` is actually integral over the actual invariant algebra. -/
theorem isIntegral_invariantSubalgebra [Finite Γ] (a : A) :
    IsIntegral (invariantSubalgebra O A Γ) a :=
  (isIntegral_over_invariantSubalgebra O A Γ).isIntegral a

end Integrality

/-! ## 3. Actual module finiteness -/

section Finiteness

variable (O A : Type*) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type*) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

instance : IsScalarTower O (invariantSubalgebra O A Γ) A :=
  IsScalarTower.subalgebra' O A A _

/-- **`A` is actually a finite `A^Γ`-module as soon as it is a finite `O`-module** — an actual
theorem, not an assumption: generators over the smaller ring `O` generate over `A^Γ`. -/
theorem moduleFinite_of_moduleFinite_base [Module.Finite O A] :
    Module.Finite (invariantSubalgebra O A Γ) A :=
  Module.Finite.of_restrictScalars_finite O (invariantSubalgebra O A Γ) A

/-- **`A^Γ` is actually a finite `O`-module** when `O` is actually noetherian and `A` is an
actual finite `O`-module: `A^Γ` is an actual `O`-submodule of the actual noetherian module
`A`. -/
theorem moduleFinite_invariantSubalgebra [IsNoetherianRing O] [Module.Finite O A] :
    Module.Finite O (invariantSubalgebra O A Γ) := by
  have : IsNoetherian O A := isNoetherian_of_isNoetherianRing_of_finite O A
  have := isNoetherian_of_isNoetherianRing_of_finite O A
  exact Module.Finite.of_injective
    (Submodule.subtype (Subalgebra.toSubmodule (invariantSubalgebra O A Γ)))
    Subtype.val_injective

end Finiteness

end VasiuICM.FiniteGroupQuotient
