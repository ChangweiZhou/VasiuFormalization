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
* `IntegralFactorization.integrallyClosedIn_localization` — the hypothesis of
  `inLift` follows for a localization at non-zero-divisors of an integrally
  closed ring; the localization need not be its full fraction ring.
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

/-! ## The affine-chart form: the *test scheme's* ring is the normal one

On an affine chart of the normalization situation the integrally closed ring is
not the base `A` but the coordinate ring `R` of the (normal) test scheme.  The
statement needed there is the following relative form, of which the absolute
lemma above is the case `A = R`.

Note that no tensor product is required: `b` is integral over `A`, so `φ b` is
integral over `A`, hence integral over `R` by `IsIntegral.tower_top`, hence
lies in `R` because `R` is integrally closed in its fraction field. -/

section Relative

variable {A : Type u} [CommRing A]
variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra A R]
variable {F : Type u} [CommRing F] [Algebra R F] [IsFractionRing R F]
variable [Algebra A F] [IsScalarTower A R F]
variable {B : Type v} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

/-- Every value of an `A`-algebra map `B →ₐ[A] F` already lies in `R`. -/
theorem exists_algebraMap_eq_of_tower (φ : B →ₐ[A] F) (b : B) :
    ∃ r : R, algebraMap R F r = φ b :=
  IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_top
      (IsIntegral.map φ (Algebra.IsIntegral.isIntegral (R := A) b)))

/-- The chosen preimage in `R`. -/
def relLiftFun (φ : B →ₐ[A] F) (b : B) : R :=
  Classical.choose (exists_algebraMap_eq_of_tower (R := R) φ b)

@[simp]
theorem algebraMap_relLiftFun (φ : B →ₐ[A] F) (b : B) :
    algebraMap R F (relLiftFun (R := R) φ b) = φ b :=
  Classical.choose_spec (exists_algebraMap_eq_of_tower (R := R) φ b)

theorem relLiftFun_criterion (φ : B →ₐ[A] F) {r : R} {b : B}
    (h : algebraMap R F r = φ b) : relLiftFun (R := R) φ b = r :=
  IsFractionRing.injective R F (by rw [algebraMap_relLiftFun, h])

/-- **The affine-chart normalization-lifting map.**

`φ` corestricted along the normal ring `R`.  It is an `A`-algebra map because
`A → F` factors through `R`. -/
def relLift (φ : B →ₐ[A] F) : B →ₐ[A] R where
  toFun := relLiftFun (R := R) φ
  map_one' := relLiftFun_criterion φ (by simp)
  map_mul' x y := IsFractionRing.injective R F (by simp)
  map_zero' := relLiftFun_criterion φ (by simp)
  map_add' x y := IsFractionRing.injective R F (by simp)
  commutes' a := relLiftFun_criterion φ (by
    rw [← IsScalarTower.algebraMap_apply A R F, AlgHom.commutes])

@[simp]
theorem algebraMap_relLift_apply (φ : B →ₐ[A] F) (b : B) :
    algebraMap R F (relLift (R := R) φ b) = φ b :=
  algebraMap_relLiftFun φ b

/-- The factorization identity, as an equality of `A`-algebra maps. -/
theorem toAlgHom_comp_relLift (φ : B →ₐ[A] F) :
    (IsScalarTower.toAlgHom A R F).comp (relLift (R := R) φ) = φ := by
  ext b
  simp

/-- **Uniqueness of the affine-chart lift.**  This is the clause that makes the
chartwise lifts glue on overlaps. -/
theorem relLift_unique (φ : B →ₐ[A] F) (ψ : B →ₐ[A] R)
    (hψ : (IsScalarTower.toAlgHom A R F).comp ψ = φ) : ψ = relLift (R := R) φ := by
  ext b
  refine IsFractionRing.injective R F ?_
  have h : algebraMap R F (ψ b) = φ b := congrArg (fun f : B →ₐ[A] F => f b) hψ
  rw [h, algebraMap_relLift_apply]

/-- **The affine-chart normalization-lifting lemma.**

Let `R` be a normal domain with fraction field `F`, an `A`-algebra, and let `B`
be an integral `A`-algebra.  Then every `A`-algebra map `B → F` factors
uniquely through `R`.

Geometrically: a morphism from a normal affine test scheme into the base, whose
generic fibre lifts through the normalization, lifts through the normalization
on that chart — uniquely, so the chartwise lifts agree on overlaps. -/
theorem existsUnique_relLift (φ : B →ₐ[A] F) :
    ∃! ψ : B →ₐ[A] R, (IsScalarTower.toAlgHom A R F).comp ψ = φ :=
  ⟨relLift (R := R) φ, toAlgHom_comp_relLift φ, fun ψ hψ => relLift_unique φ ψ hψ⟩

end Relative

/-! ## The form the geometry actually needs: integrally closed *in* a given ring

On a chart of the normalization situation the test scheme `Spec R` is flat over
the arithmetic base `Spec O`, so its **generic fibre is `Spec (R ⊗_O K)`**, not
`Spec (Frac R)`.  For `O` a discrete valuation ring with uniformizer `π` this is
`Spec (R[1/π])`, and normality of the test scheme says that `R` is integrally
closed **in** `R[1/π]` — which is `IsIntegrallyClosedIn R F`, not
`IsIntegrallyClosed R`.

So the section above, stated with `IsFractionRing R F`, is not yet in the shape
the geometry consumes.  This section removes that mismatch: `F` is an arbitrary
`R`-algebra in which `R` is integrally closed, and both the domain hypothesis
and the fraction-field hypothesis disappear.  The previous section is the case
`F = Frac R`.

Injectivity of `R → F`, which the uniqueness half needs, is part of
`IsIntegrallyClosedIn` rather than an extra assumption. -/

section RelativeIn

variable {A : Type u} [CommRing A]
variable {R : Type u} [CommRing R] [Algebra A R]
variable {F : Type u} [CommRing F] [Algebra R F] [IsIntegrallyClosedIn R F]
variable [Algebra A F] [IsScalarTower A R F]
variable {B : Type v} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

/-- `R → F` is injective, as part of being integrally closed in `F`. -/
theorem algebraMap_injective_in (R F : Type u) [CommRing R] [CommRing F] [Algebra R F]
    [IsIntegrallyClosedIn R F] : Function.Injective (algebraMap R F) :=
  IsIntegralClosure.algebraMap_injective R R F

/-- Every value of an `A`-algebra map `B →ₐ[A] F` lies in `R`. -/
theorem exists_algebraMap_eq_in (φ : B →ₐ[A] F) (b : B) :
    ∃ r : R, algebraMap R F r = φ b :=
  IsIntegrallyClosedIn.isIntegral_iff.mp
    (IsIntegral.tower_top
      (IsIntegral.map φ (Algebra.IsIntegral.isIntegral (R := A) b)))

/-- The chosen preimage in `R`. -/
def inLiftFun (φ : B →ₐ[A] F) (b : B) : R :=
  Classical.choose (exists_algebraMap_eq_in (R := R) φ b)

@[simp]
theorem algebraMap_inLiftFun (φ : B →ₐ[A] F) (b : B) :
    algebraMap R F (inLiftFun (R := R) φ b) = φ b :=
  Classical.choose_spec (exists_algebraMap_eq_in (R := R) φ b)

theorem inLiftFun_criterion (φ : B →ₐ[A] F) {r : R} {b : B}
    (h : algebraMap R F r = φ b) : inLiftFun (R := R) φ b = r :=
  algebraMap_injective_in R F (by rw [algebraMap_inLiftFun, h])

/-- **The chart lifting map, in the form the geometry needs.** -/
def inLift (φ : B →ₐ[A] F) : B →ₐ[A] R where
  toFun := inLiftFun (R := R) φ
  map_one' := inLiftFun_criterion φ (by simp)
  map_mul' x y := algebraMap_injective_in R F (by simp)
  map_zero' := inLiftFun_criterion φ (by simp)
  map_add' x y := algebraMap_injective_in R F (by simp)
  commutes' a := inLiftFun_criterion φ (by
    rw [← IsScalarTower.algebraMap_apply A R F, AlgHom.commutes])

@[simp]
theorem algebraMap_inLift_apply (φ : B →ₐ[A] F) (b : B) :
    algebraMap R F (inLift (R := R) φ b) = φ b :=
  algebraMap_inLiftFun (R := R) φ b

theorem toAlgHom_comp_inLift (φ : B →ₐ[A] F) :
    (IsScalarTower.toAlgHom A R F).comp (inLift (R := R) φ) = φ := by
  ext b
  simp

theorem inLift_unique (φ : B →ₐ[A] F) (ψ : B →ₐ[A] R)
    (hψ : (IsScalarTower.toAlgHom A R F).comp ψ = φ) : ψ = inLift (R := R) φ := by
  ext b
  refine algebraMap_injective_in R F ?_
  have h : algebraMap R F (ψ b) = φ b := congrArg (fun g : B →ₐ[A] F => g b) hψ
  rw [h, algebraMap_inLift_apply]

/-- **The chart normalization-lifting lemma, in the shape the normalization
situation consumes.**

`R` is the coordinate ring of a normal affine test scheme, `F` the coordinate
ring of its generic fibre, `B` the normalization ring.  No domain hypothesis and
no fraction field: only that `R` is integrally closed in `F`. -/
theorem existsUnique_inLift (φ : B →ₐ[A] F) :
    ∃! ψ : B →ₐ[A] R, (IsScalarTower.toAlgHom A R F).comp ψ = φ :=
  ⟨inLift (R := R) φ, toAlgHom_comp_inLift φ, fun ψ hψ => inLift_unique φ ψ hψ⟩

end RelativeIn

section Localization

open scoped nonZeroDivisors

/-- An integrally closed ring is integrally closed in any localization at
non-zero-divisors. The localization embeds into the total fraction ring, so
integrality there descends back to the original ring. No domain hypothesis is
needed, and the localization is not identified with the fraction ring. -/
theorem integrallyClosedIn_localization
    (R F : Type*) [CommRing R] [CommRing F] [Algebra R F]
    [IsIntegrallyClosed R] (M : Submonoid R) [IsLocalization M F]
    (hM : M ≤ R⁰) : IsIntegrallyClosedIn R F := by
  let hunit : ∀ x : M, IsUnit (algebraMap R (FractionRing R) x) :=
    fun x => IsLocalization.map_units (FractionRing R) ⟨x.1, hM x.2⟩
  let j : F →ₐ[R] FractionRing R :=
    IsLocalization.liftAlgHom (f := Algebra.ofId R (FractionRing R)) hunit
  have hj : Function.Injective j := by
    change Function.Injective (IsLocalization.lift hunit : F → FractionRing R)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact (IsLocalization.injective F hM).eq_iff.trans
      (IsFractionRing.injective R (FractionRing R)).eq_iff.symm
  exact j.isIntegrallyClosedIn hj inferInstance

end Localization

end IntegralFactorization
end VasiuICM

#print axioms VasiuICM.IntegralFactorization.lift
#print axioms VasiuICM.IntegralFactorization.existsUnique_lift
#print axioms VasiuICM.IntegralFactorization.existsUnique_relLift
#print axioms VasiuICM.IntegralFactorization.existsUnique_inLift
