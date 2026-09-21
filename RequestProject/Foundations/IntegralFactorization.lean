import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Factorization of an integral algebra map through an integrally closed base

This is the affine heart of the normalization-lifting step of [Va3, 3.4.1]
(Stacks 035Q).  It is pure commutative algebra: no scheme, no test class and no
extension property occurs here.

Let `A` be an integrally closed domain with fraction field `K`, and let `B` be an
integral `A`-algebra.  Then **every** `A`-algebra map `φ : B →ₐ[A] K` factors
uniquely through `A`:

```text
        φ
   B ───────→ K
    ╲        ↗
   ψ ╲     ╱ algebraMap A K
      ↘   ╱
        A
```

The argument is the classical one: each `b : B` is integral over `A`, hence
`φ b` is integral over `A`, hence lies in `A` because `A` is integrally closed
in `K`; uniqueness is injectivity of `A → K`.

Geometrically this is exactly why a morphism from a *normal* test scheme into
the ambient model, whose generic fibre lifts through the normalization, lifts on
an affine chart — and the uniqueness clause is what makes the affine lifts glue.

## Contents (no `sorry`, no new axioms)

* `IntegralFactorization.exists_algebraMap_eq` — pointwise integrality.
* `IntegralFactorization.lift` — the factoring `A`-algebra map `B →ₐ[A] A`.
* `IntegralFactorization.algebraMap_comp_lift` — it really factors `φ`.
* `IntegralFactorization.lift_unique` — uniqueness.
* `IntegralFactorization.existsUnique_lift` — the two combined, in the `∃!`
  shape consumed by the scheme-level gluing argument.
-/

-- `IsDomain A` is carried by the section for `IsIntegrallyClosed`/`IsFractionRing`;
-- individual lemmas need not mention it.
set_option linter.unusedSectionVars false

noncomputable section

namespace VasiuICM
namespace IntegralFactorization

universe u v

variable {A : Type u} [CommRing A] [IsDomain A]
variable {K : Type u} [CommRing K] [Algebra A K] [IsFractionRing A K]
variable {B : Type v} [CommRing B] [Algebra A B]

section Integral

variable [IsIntegrallyClosed A] [Algebra.IsIntegral A B]

/-- **Every value of an `A`-algebra map `B →ₐ[A] K` comes from `A`.**

`b` is integral over `A` because `B` is an integral `A`-algebra; `φ b` is then
integral over `A` because `φ` is an `A`-algebra map; and an element of `K`
integral over `A` lies in the image of `A` because `A` is integrally closed. -/
theorem exists_algebraMap_eq (φ : B →ₐ[A] K) (b : B) :
    ∃ a : A, algebraMap A K a = φ b :=
  IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.map φ (Algebra.IsIntegral.isIntegral (R := A) b))

/-- The chosen preimage in `A` of `φ b`. -/
def liftFun (φ : B →ₐ[A] K) (b : B) : A :=
  Classical.choose (exists_algebraMap_eq φ b)

@[simp]
theorem algebraMap_liftFun (φ : B →ₐ[A] K) (b : B) :
    algebraMap A K (liftFun φ b) = φ b :=
  Classical.choose_spec (exists_algebraMap_eq φ b)

/-- `A → K` is injective, so `liftFun` is determined by `algebraMap_liftFun`. -/
theorem liftFun_injective_criterion (φ : B →ₐ[A] K) {a : A} {b : B}
    (h : algebraMap A K a = φ b) : liftFun φ b = a :=
  IsFractionRing.injective A K (by rw [algebraMap_liftFun, h])

/-- **The factoring `A`-algebra map.**  `φ` corestricted to `A`. -/
def lift (φ : B →ₐ[A] K) : B →ₐ[A] A where
  toFun := liftFun φ
  map_one' := liftFun_injective_criterion φ (by simp)
  map_mul' x y := IsFractionRing.injective A K (by simp)
  map_zero' := liftFun_injective_criterion φ (by simp)
  map_add' x y := IsFractionRing.injective A K (by simp)
  commutes' a := liftFun_injective_criterion φ (by simp)

@[simp]
theorem lift_apply (φ : B →ₐ[A] K) (b : B) : lift φ b = liftFun φ b := rfl

/-- **The factorization identity**: `algebraMap A K ∘ lift φ = φ`. -/
@[simp]
theorem algebraMap_lift_apply (φ : B →ₐ[A] K) (b : B) :
    algebraMap A K (lift φ b) = φ b :=
  algebraMap_liftFun φ b

/-- The factorization identity as an equality of `A`-algebra maps. -/
theorem algebraMap_comp_lift (φ : B →ₐ[A] K) :
    (Algebra.ofId A K).comp (lift φ) = φ := by
  ext b
  simp

/-- **Uniqueness of the factorization.** -/
theorem lift_unique (φ : B →ₐ[A] K) (ψ : B →ₐ[A] A)
    (hψ : (Algebra.ofId A K).comp ψ = φ) : ψ = lift φ := by
  ext b
  refine IsFractionRing.injective A K ?_
  have h : algebraMap A K (ψ b) = φ b := congrArg (fun f : B →ₐ[A] K => f b) hψ
  rw [h, algebraMap_lift_apply]

/-- **The affine normalization-lifting lemma.**

An `A`-algebra map from an integral `A`-algebra to the fraction field of an
integrally closed domain `A` factors through `A`, uniquely. -/
theorem existsUnique_lift (φ : B →ₐ[A] K) :
    ∃! ψ : B →ₐ[A] A, (Algebra.ofId A K).comp ψ = φ :=
  ⟨lift φ, algebraMap_comp_lift φ, fun ψ hψ => lift_unique φ ψ hψ⟩

end Integral

end IntegralFactorization
end VasiuICM

#print axioms VasiuICM.IntegralFactorization.lift
#print axioms VasiuICM.IntegralFactorization.existsUnique_lift
