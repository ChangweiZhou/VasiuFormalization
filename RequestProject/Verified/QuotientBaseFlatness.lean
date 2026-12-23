import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic

/-!
# Flatness over a quotient base

The `n`-chart descent of this project reduces its flatness obligation to *chart
flatness*: flatness of each chart coordinate algebra over its **own** quotient
base `R ⧸ I i`, rather than over the global base `R`.  This file relates the
two.

* `Module.baseChangeEquivOfSurjective` — for a surjective `algebraMap R → S`
  and an `S`-module `M`, the base change `S ⊗[R] M` is `M` itself;
* `Module.Flat.of_surjective_algebraMap` — hence **global flatness implies
  chart flatness**: an `S`-module that is flat over `R` is flat over `S`.  This
  is a new, purely algebraic route to the chart-flatness obligation, needing no
  smoothness or local freeness;
* `Module.Flat.of_quotient_base` — the same for `S = R ⧸ I`.

For a chart cut out by an idempotent — a *clopen* chart — the converse holds
too, because such a chart quotient is a direct summand of the base:

* `Module.Projective.quotient_span_singleton_of_isIdempotentElem` and
  `Module.Flat.quotient_span_singleton_of_isIdempotentElem` — `R ⧸ (e)` is a
  projective, hence flat, `R`-module when `e` is idempotent;
* `Module.flat_iff_flat_quotient_of_isIdempotentElem` — for a module over the
  clopen chart base `R ⧸ (e)`, flatness over `R` and flatness over `R ⧸ (e)`
  are *equivalent*.  So over an idempotent cover the chart-flatness obligation
  of the descent is exactly flatness over the global base.
-/

namespace VasiuICM

universe u v w

open TensorProduct

namespace Module

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- **Base change along a surjection is trivial on modules already defined over
the target.**  If `algebraMap R S` is surjective and `M` is an `S`-module, then
`S ⊗[R] M ≃ₗ[S] M`. -/
noncomputable def baseChangeEquivOfSurjective (h : Function.Surjective (algebraMap R S)) :
    (S ⊗[R] M) ≃ₗ[S] M := by
  refine LinearEquiv.ofBijective ((LinearMap.id : M →ₗ[R] M).liftBaseChange S) ⟨?_, ?_⟩
  · have hinv : ∀ x : S ⊗[R] M,
        (TensorProduct.mk R S M) 1 ((LinearMap.id : M →ₗ[R] M).liftBaseChange S x) = x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul s m =>
          obtain ⟨r, rfl⟩ := h s
          simp [LinearMap.liftBaseChange_tmul, TensorProduct.smul_tmul',
            Algebra.algebraMap_eq_smul_one]
    exact fun x y hxy => by rw [← hinv x, ← hinv y, hxy]
  · exact fun m => ⟨1 ⊗ₜ m, by simp⟩

/-- **Global flatness implies chart flatness.**  If `algebraMap R S` is
surjective and an `S`-module `M` is flat over `R`, then it is flat over `S`. -/
theorem Flat.of_surjective_algebraMap [Module.Flat R M]
    (h : Function.Surjective (algebraMap R S)) : Module.Flat S M := by
  letI : Module.Flat S (S ⊗[R] M) := Module.Flat.baseChange R S M
  exact Module.Flat.of_linearEquiv (baseChangeEquivOfSurjective h).symm

end Module

namespace Module

variable {R : Type u} [CommRing R] (I : Ideal R)
variable {M : Type w} [AddCommGroup M] [Module R M] [Module (R ⧸ I) M]
  [IsScalarTower R (R ⧸ I) M]

/-- **Chart flatness from global flatness.**  A module over the chart base
`R ⧸ I` which is flat over the global base `R` is flat over `R ⧸ I`. -/
theorem Flat.of_quotient_base [Module.Flat R M] : Module.Flat (R ⧸ I) M :=
  Module.Flat.of_surjective_algebraMap Ideal.Quotient.mk_surjective

end Module

namespace Module

variable {R : Type u} [CommRing R]

/-- A chart cut out by an idempotent is a direct summand of the base: `R ⧸ (e)`
is a projective `R`-module. -/
theorem Projective.quotient_span_singleton_of_isIdempotentElem {e : R}
    (he : IsIdempotentElem e) : Module.Projective R (R ⧸ Ideal.span {e}) := by
  have he' : e * e = e := he
  have hker : ∀ r ∈ Ideal.span {e}, (1 - e) * r = 0 := by
    intro r hr
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    linear_combination (-a) * he'
  let i : (R ⧸ Ideal.span {e}) →ₗ[R] R :=
    Submodule.liftQ _ ((1 - e) • (LinearMap.id : R →ₗ[R] R)) (by
      intro r hr
      simpa [smul_eq_mul] using! hker r hr)
  refine Module.Projective.of_split i (Submodule.mkQ _) (LinearMap.ext fun x => ?_)
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  show Submodule.Quotient.mk ((1 - e) * r) = Submodule.Quotient.mk r
  refine (Submodule.Quotient.eq _).2 ?_
  have hrw : (1 - e) * r - r = (-r) * e := by ring
  rw [hrw]
  exact Ideal.mem_span_singleton'.2 ⟨-r, rfl⟩

/-- A clopen chart base is flat over the global base. -/
theorem Flat.quotient_span_singleton_of_isIdempotentElem {e : R} (he : IsIdempotentElem e) :
    Module.Flat R (R ⧸ Ideal.span {e}) := by
  letI := Projective.quotient_span_singleton_of_isIdempotentElem he
  exact Module.Flat.of_projective

/-- **Over a clopen chart, chart flatness and global flatness agree.**  For a
module over the chart base `R ⧸ (e)` with `e` idempotent, flatness over `R` is
equivalent to flatness over `R ⧸ (e)`. -/
theorem flat_iff_flat_quotient_of_isIdempotentElem {e : R} (he : IsIdempotentElem e)
    (M : Type w) [AddCommGroup M] [Module R M] [Module (R ⧸ Ideal.span {e}) M]
    [IsScalarTower R (R ⧸ Ideal.span {e}) M] :
    Module.Flat R M ↔ Module.Flat (R ⧸ Ideal.span {e}) M := by
  constructor
  · intro _
    exact Module.Flat.of_quotient_base _
  · intro _
    letI := Flat.quotient_span_singleton_of_isIdempotentElem he
    exact Module.Flat.trans R (R ⧸ Ideal.span {e}) M

end Module

end VasiuICM
