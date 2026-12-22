import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.VecNotation

/-!
# Quotient-base geometry of Vasiu §4.3.6(3)

This module builds the **actual base rings** of the corrected AE.3 descent
diagram out of the chart ideals `I_i ⊂ R` of Vasiu §4.3.6(3):

```text
component base i      = R / I_i
pairwise overlap      = R / (I_i + I_j)
triple overlap        = R / (I_i + I_j + I_k)
```

Nothing here migrates an affine group: this is the base-ring layer only, and it
exists because the earlier formalization treated the overlap base as `D.R`
itself (retracted in `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`).

Contents:

* `IsCodimensionZeroComponentIdeal` — the source condition "`I` is an
  intersection of codimension-zero primes", stated **concretely** with
  Mathlib's `minimalPrimes`, not as an opaque interface;
* `ComponentIdealFamily` — the source family `I_1, …, I_r` together with the
  two source conditions, including `⋂_i I_i = ⊥` as a literal `iInf`;
* the generic quotient-base layer `componentBase`, `overlapIdeal`,
  `overlapBase`, `tripleOverlapIdeal`, `tripleOverlapBase` with all canonical
  quotient maps, the symmetry `overlapBaseComm`, and the commuting triangles;
* an explicit **anti-collapse example** over `ℚ[x, y]` showing that the four
  rings `R`, `R/I₁`, `R/I₂`, `R/(I₁+I₂)` are genuinely different.

**File split (O2, 2026-08-14).**  This module carries the part of the former
`RequestProject/Conditional/AE3QuotientBase.lean` that does *not* mention the
corrected AE.3 source package.  The split is what allows the source package
itself to consume the `π`-localization base spine
(`RequestProject/Conditional/AE3PiLocalizationBase.lean`, which needs the
quotient bases) without an import cycle; the package-facing wrappers stay in
`AE3QuotientBase.lean`.
-/
namespace VasiuICM

universe u v

namespace QuotientBaseGeometry

/-! ## The source conditions on the family `I_1, …, I_r` -/

/-- **Vasiu §4.3.6(3), condition on a chart ideal.**  In the source each `I_i`
is an *intersection of codimension-zero primes* of `R`.  A codimension-zero
prime is a prime of height zero, i.e. a minimal prime of `R`, and Mathlib
provides exactly this set as `minimalPrimes R`.  So the source condition is
recorded literally: `I` is the infimum of a set of minimal primes.

This is a **concrete definition, not a postulated interface**: no external
theorem is invoked, and the condition can be checked or refuted for a given
ideal (see `IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top` for a base which
is a domain, where it collapses).

The empty family is allowed, so `⊤ = sInf ∅` satisfies the condition; the
source's own families are nonempty, and nothing below uses the empty case. -/
def IsCodimensionZeroComponentIdeal {R : Type u} [CommRing R] (I : Ideal R) : Prop :=
  ∃ S : Set (Ideal R), S ⊆ minimalPrimes R ∧ I = sInf S

/-- A single minimal prime is an intersection of codimension-zero primes. -/
theorem IsCodimensionZeroComponentIdeal.of_mem_minimalPrimes {R : Type u} [CommRing R]
    {p : Ideal R} (hp : p ∈ minimalPrimes R) : IsCodimensionZeroComponentIdeal p :=
  ⟨{p}, by simpa using! hp, by simp⟩

/-- The unit ideal is the empty intersection of codimension-zero primes. -/
theorem isCodimensionZeroComponentIdeal_top {R : Type u} [CommRing R] :
    IsCodimensionZeroComponentIdeal (⊤ : Ideal R) :=
  ⟨∅, by simp, by simp⟩

/-- **Audit consequence.**  Over an *integral* base the source condition
collapses: the only minimal prime of a domain is `⊥`, so an intersection of
codimension-zero primes is either `⊥` or `⊤`, and every component base `R/I_i`
is either `R` itself or the zero ring.

This is recorded because the corrected-AE.3 source package
`VasiuAE3ActualSourceData` currently carries `IsDomain R`; the chart geometry of
Vasiu §4.3.6(3) is therefore *not* about that integral base, and attaching the
condition to it would force the very collapse this module is built to prevent.
See `AE3_QUOTIENT_BASE_INFRASTRUCTURE_REPORT.md`. -/
theorem IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top {R : Type u} [CommRing R]
    [IsDomain R] {I : Ideal R} (hI : IsCodimensionZeroComponentIdeal I) :
    I = ⊥ ∨ I = ⊤ := by
  obtain ⟨S, hS, rfl⟩ := hI
  rw [IsDomain.minimalPrimes_eq_singleton_bot] at hS
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨p, hp⟩
  · exact Or.inr (by simp)
  · refine Or.inl (le_antisymm (sInf_le_of_le hp ?_) bot_le)
    exact le_of_eq (hS hp)

/-- **The chart-ideal family of Vasiu §4.3.6(3).**  An indexed family of ideals
`I_i ⊂ R` subject to the two source conditions: each `I_i` is an intersection of
codimension-zero primes, and `⋂_i I_i = 0`.  The intersection condition is
recorded concretely as `⨅ i, ideal i = ⊥`.

Only hypotheses about the independently given family `ideal` occur as fields;
nothing here is a caller-selected proposition. -/
structure ComponentIdealFamily (R : Type u) [CommRing R] (Index : Type v) where
  /-- The chart ideals `I_i`. -/
  ideal : Index → Ideal R
  /-- Each `I_i` is an intersection of codimension-zero primes. -/
  ideal_isCodimensionZeroComponent : ∀ i, IsCodimensionZeroComponentIdeal (ideal i)
  /-- `⋂_i I_i = 0`, the second source condition of Vasiu §4.3.6(3). -/
  iInf_ideal_eq_bot : ⨅ i, ideal i = ⊥

/-- **Nonvacuity of `ComponentIdealFamily`.**  Over a domain with a nonempty
index the constant family `I_i = ⊥` satisfies both source conditions.  This is a
degenerate witness — it is exactly the collapse described in
`IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top` — and it is recorded only so
that the structure is not vacuous. -/
def ComponentIdealFamily.bot (R : Type u) [CommRing R] [IsDomain R] (Index : Type v)
    [Nonempty Index] : ComponentIdealFamily R Index where
  ideal _ := ⊥
  ideal_isCodimensionZeroComponent _ :=
    IsCodimensionZeroComponentIdeal.of_mem_minimalPrimes
      (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; exact rfl)
  iInf_ideal_eq_bot := by simp

/-! ## Component bases `R / I_i` -/

variable {R : Type u} [CommRing R] {Index : Type v}

/-- **The component base of Vasiu §4.3.6(3)**: the ring `R / I_i` over which the
local reductive closure `H'_i` lives.  All canonical instances (`CommRing`,
`Algebra R`) are the ones Mathlib installs on a quotient ring; none is chosen
here. -/
abbrev componentBase (I : Index → Ideal R) (i : Index) : Type u := R ⧸ I i

/-- The canonical quotient ring map `R → R / I_i`. -/
def componentQuotient (I : Index → Ideal R) (i : Index) : R →+* componentBase I i :=
  Ideal.Quotient.mk (I i)

/-- The canonical quotient map as an `R`-algebra map: the strongest form
supported by Mathlib, since `R / I_i` is canonically an `R`-algebra. -/
def componentQuotientAlgHom (I : Index → Ideal R) (i : Index) : R →ₐ[R] componentBase I i :=
  Ideal.Quotient.mkₐ R (I i)

@[simp] theorem componentQuotientAlgHom_apply (I : Index → Ideal R) (i : Index) (x : R) :
    componentQuotientAlgHom I i x = componentQuotient I i x := rfl

theorem componentQuotient_surjective (I : Index → Ideal R) (i : Index) :
    Function.Surjective (componentQuotient I i) :=
  Ideal.Quotient.mk_surjective

@[simp] theorem componentQuotient_eq_zero_iff (I : Index → Ideal R) (i : Index) (x : R) :
    componentQuotient I i x = 0 ↔ x ∈ I i :=
  Ideal.Quotient.eq_zero_iff_mem

/-- If a ring map kills an ideal, the target carries the induced algebra
structure over the quotient.  This is the algebra-structure bridge needed when
a source theorem proves that a component ideal acts trivially on a global
chart-coordinate algebra. -/
noncomputable def quotientAlgebraOfIdealMapEqZero
    (J : Ideal R) {A : Type u} [CommRing A]
    (f : R →+* A) (hf : ∀ r ∈ J, f r = 0) :
    Algebra (R ⧸ J) A :=
  (Ideal.Quotient.lift J f hf).toAlgebra

@[simp]
theorem algebraMap_quotientAlgebraOfIdealMapEqZero_mk
    (J : Ideal R) {A : Type u} [CommRing A]
    (f : R →+* A) (hf : ∀ r ∈ J, f r = 0) (r : R) :
    letI : Algebra (R ⧸ J) A :=
      quotientAlgebraOfIdealMapEqZero J f hf
    algebraMap (R ⧸ J) A (Ideal.Quotient.mk J r) = f r := by
  rfl

/-- Component-base specialization of
`quotientAlgebraOfIdealMapEqZero`. -/
noncomputable def componentBaseAlgebraOfIdealMapEqZero
    (I : Index → Ideal R) (i : Index) {A : Type u} [CommRing A]
    (f : R →+* A) (hf : ∀ r ∈ I i, f r = 0) :
    Algebra (componentBase I i) A :=
  quotientAlgebraOfIdealMapEqZero (I i) f hf

@[simp]
theorem algebraMap_componentBaseAlgebraOfIdealMapEqZero_componentQuotient
    (I : Index → Ideal R) (i : Index) {A : Type u} [CommRing A]
    (f : R →+* A) (hf : ∀ r ∈ I i, f r = 0) (r : R) :
    letI : Algebra (componentBase I i) A :=
      componentBaseAlgebraOfIdealMapEqZero I i f hf
    algebraMap (componentBase I i) A (componentQuotient I i r) = f r := by
  rfl

/-- If two component ideals have zero intersection, every field-valued point
of the base factors through at least one of the two component quotients.

This is the affine algebra form of the source observation used after reducing
to two components: a map from `R` to a field cannot see nonzero elements from
both components when their product lies in the zero intersection. -/
theorem ideal_le_ker_or_ideal_le_ker_of_inf_eq_bot
    (I J : Ideal R) {K : Type u} [Field K] (f : R →+* K)
    (hIJ : I ⊓ J = ⊥) :
    I ≤ RingHom.ker f ∨ J ≤ RingHom.ker f := by
  by_contra h
  rw [not_or] at h
  obtain ⟨x, hxI, hxker⟩ := SetLike.not_le_iff_exists.mp h.1
  obtain ⟨y, hyJ, hyker⟩ := SetLike.not_le_iff_exists.mp h.2
  have hxy_mem : x * y ∈ I ⊓ J :=
    ⟨I.mul_mem_right y hxI, J.mul_mem_left x hyJ⟩
  have hxy_zero : x * y = 0 := by
    have : x * y ∈ (⊥ : Ideal R) := by
      simpa [hIJ] using! hxy_mem
    exact Ideal.mem_bot.mp this
  have hx_ne : f x ≠ 0 := by
    simpa [RingHom.mem_ker] using! hxker
  have hy_ne : f y ≠ 0 := by
    simpa [RingHom.mem_ker] using! hyker
  have hmap_xy : f x * f y = 0 := by
    simpa [map_mul] using! congrArg f hxy_zero
  exact (mul_ne_zero hx_ne hy_ne) hmap_xy

/-- Component-family specialization of
`ideal_le_ker_or_ideal_le_ker_of_inf_eq_bot`.  Whenever the selected pair of
component ideals has zero intersection, a field-valued point of `R` factors
through one of the two corresponding component bases. -/
theorem ComponentIdealFamily.ideal_le_ker_or_ideal_le_ker
    (I : ComponentIdealFamily R Index) (i j : Index)
    {K : Type u} [Field K] (f : R →+* K)
    (hij : I.ideal i ⊓ I.ideal j = ⊥) :
    I.ideal i ≤ RingHom.ker f ∨ I.ideal j ≤ RingHom.ker f :=
  ideal_le_ker_or_ideal_le_ker_of_inf_eq_bot (I.ideal i) (I.ideal j) f hij

/-! ## Pairwise overlap bases `R / (I_i + I_j)` -/

/-- **The pairwise overlap ideal of Vasiu §4.3.6(3)**: the ideal sum
`I_i + I_j`, written as the lattice join `I_i ⊔ I_j` (for ideals the join *is*
the sum). -/
def overlapIdeal (I : Index → Ideal R) (i j : Index) : Ideal R := I i ⊔ I j

theorem overlapIdeal_eq_sup (I : Index → Ideal R) (i j : Index) :
    overlapIdeal I i j = I i ⊔ I j := rfl

/-- The overlap ideal is symmetric: `I_i + I_j = I_j + I_i`. -/
theorem overlapIdeal_comm (I : Index → Ideal R) (i j : Index) :
    overlapIdeal I i j = overlapIdeal I j i := sup_comm _ _

/-- The overlap of a chart with itself is the chart ideal: `I_i + I_i = I_i`. -/
theorem overlapIdeal_idem (I : Index → Ideal R) (i : Index) :
    overlapIdeal I i i = I i := sup_idem _

theorem le_overlapIdeal_left (I : Index → Ideal R) (i j : Index) :
    I i ≤ overlapIdeal I i j := le_sup_left

theorem le_overlapIdeal_right (I : Index → Ideal R) (i j : Index) :
    I j ≤ overlapIdeal I i j := le_sup_right

/-- **The pairwise overlap base of Vasiu §4.3.6(3)**: the ring
`R_{ij} = R / (I_i + I_j)` over which the two local closures are compared.  This
is the ring that the retracted earlier architecture replaced by `R`. -/
abbrev overlapBase (I : Index → Ideal R) (i j : Index) : Type u := R ⧸ overlapIdeal I i j

/-- The canonical quotient ring map `R → R / (I_i + I_j)`. -/
def overlapQuotient (I : Index → Ideal R) (i j : Index) : R →+* overlapBase I i j :=
  Ideal.Quotient.mk (overlapIdeal I i j)

/-- The canonical quotient map `R → R / (I_i + I_j)` as an `R`-algebra map. -/
def overlapQuotientAlgHom (I : Index → Ideal R) (i j : Index) : R →ₐ[R] overlapBase I i j :=
  Ideal.Quotient.mkₐ R (overlapIdeal I i j)

/-- **Canonical restriction from the `i`-component base to the overlap base.**
Constructed from `I_i ≤ I_i + I_j` by the universal property of the quotient;
it is not postulated. -/
def componentToOverlapLeft (I : Index → Ideal R) (i j : Index) :
    componentBase I i →ₐ[R] overlapBase I i j :=
  Ideal.Quotient.factorₐ R (le_overlapIdeal_left I i j)

/-- **Canonical restriction from the `j`-component base to the overlap base**,
constructed from `I_j ≤ I_i + I_j`. -/
def componentToOverlapRight (I : Index → Ideal R) (i j : Index) :
    componentBase I j →ₐ[R] overlapBase I i j :=
  Ideal.Quotient.factorₐ R (le_overlapIdeal_right I i j)

@[simp] theorem componentToOverlapLeft_mk (I : Index → Ideal R) (i j : Index) (x : R) :
    componentToOverlapLeft I i j (componentQuotient I i x) = overlapQuotient I i j x := rfl

@[simp] theorem componentToOverlapRight_mk (I : Index → Ideal R) (i j : Index) (x : R) :
    componentToOverlapRight I i j (componentQuotient I j x) = overlapQuotient I i j x := rfl

/-- The left restriction triangle `R → R/I_i → R/(I_i+I_j)` commutes. -/
theorem componentToOverlapLeft_comp_componentQuotient (I : Index → Ideal R) (i j : Index) :
    ((componentToOverlapLeft I i j : componentBase I i →ₐ[R] overlapBase I i j).toRingHom).comp
        (componentQuotient I i) = overlapQuotient I i j :=
  rfl

/-- The right restriction triangle `R → R/I_j → R/(I_i+I_j)` commutes. -/
theorem componentToOverlapRight_comp_componentQuotient (I : Index → Ideal R) (i j : Index) :
    ((componentToOverlapRight I i j : componentBase I j →ₐ[R] overlapBase I i j).toRingHom).comp
        (componentQuotient I j) = overlapQuotient I i j :=
  rfl

theorem componentToOverlapLeft_surjective (I : Index → Ideal R) (i j : Index) :
    Function.Surjective (componentToOverlapLeft I i j) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := overlapIdeal I i j) y
  exact ⟨componentQuotient I i x, rfl⟩

theorem componentToOverlapRight_surjective (I : Index → Ideal R) (i j : Index) :
    Function.Surjective (componentToOverlapRight I i j) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := overlapIdeal I i j) y
  exact ⟨componentQuotient I j x, rfl⟩

/-- **The kernel of the left component-to-overlap map is the other chart's
ideal.**  Passing from `R/I_i` to `R/(I_i+I_j)` kills exactly the image of
`I_j`. -/
theorem ker_componentToOverlapLeft (I : Index → Ideal R) (i j : Index) :
    RingHom.ker (componentToOverlapLeft I i j).toRingHom =
      Ideal.map (componentQuotient I i) (I j) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I i) x
    have hr : overlapQuotient I i j r = 0 := hx
    have hmem : r ∈ overlapIdeal I i j :=
      Ideal.Quotient.eq_zero_iff_mem.mp hr
    obtain ⟨a, ha, b, hb, hsum⟩ := Submodule.mem_sup.mp hmem
    have : componentQuotient I i r = componentQuotient I i b := by
      rw [← hsum, map_add,
        show componentQuotient I i a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,
        zero_add]
    rw [show Ideal.Quotient.mk (I i) r = componentQuotient I i r from rfl, this]
    exact Ideal.mem_map_of_mem _ hb
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    show overlapQuotient I i j r = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (le_overlapIdeal_right I i j hr)

/-- The same statement for the right component-to-overlap map. -/
theorem ker_componentToOverlapRight (I : Index → Ideal R) (i j : Index) :
    RingHom.ker (componentToOverlapRight I i j).toRingHom =
      Ideal.map (componentQuotient I j) (I i) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := I j) x
    have hr : overlapQuotient I i j r = 0 := hx
    have hmem : r ∈ overlapIdeal I i j :=
      Ideal.Quotient.eq_zero_iff_mem.mp hr
    obtain ⟨a, ha, b, hb, hsum⟩ := Submodule.mem_sup.mp hmem
    have : componentQuotient I j r = componentQuotient I j a := by
      rw [← hsum, map_add,
        show componentQuotient I j b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,
        add_zero]
    rw [show Ideal.Quotient.mk (I j) r = componentQuotient I j r from rfl, this]
    exact Ideal.mem_map_of_mem _ ha
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    show overlapQuotient I i j r = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (le_overlapIdeal_left I i j hr)


/-! ## Symmetry of the overlap base -/

/-- **Canonical symmetry of the overlap bases**, an `R`-algebra isomorphism
`R/(I_i+I_j) ≃ R/(I_j+I_i)` derived from the ideal identity
`I_i + I_j = I_j + I_i` (`overlapIdeal_comm`).  It is a construction, not a
supplied datum. -/
def overlapBaseComm (I : Index → Ideal R) (i j : Index) :
    overlapBase I i j ≃ₐ[R] overlapBase I j i :=
  Ideal.quotientEquivAlgOfEq R (overlapIdeal_comm I i j)

@[simp] theorem overlapBaseComm_mk (I : Index → Ideal R) (i j : Index) (x : R) :
    overlapBaseComm I i j (overlapQuotient I i j x) = overlapQuotient I j i x := rfl

/-- The symmetry exchanges the two canonical restrictions. -/
theorem overlapBaseComm_comp_componentToOverlapLeft (I : Index → Ideal R) (i j : Index) :
    (overlapBaseComm I i j).toAlgHom.comp (componentToOverlapLeft I i j)
      = componentToOverlapRight I j i := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I i) x
  rfl

/-- The symmetry is an involution. -/
@[simp] theorem overlapBaseComm_symm_apply (I : Index → Ideal R) (i j : Index)
    (x : overlapBase I i j) : overlapBaseComm I j i (overlapBaseComm I i j x) = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := overlapIdeal I i j) x
  rfl

/-! ## Triple overlap bases `R / (I_i + I_j + I_k)`

**Disclosure.**  The triple overlap is a *descent-formalization construction*,
not a verbatim Vasiu definition.  Vasiu §4.3.6(3) reduces the comparison to two
components and introduces only `R_12 = R/(I_1+I_2)`; the ring
`R/(I_i+I_j+I_k)` below is the base over which the cocycle condition of a
general affine-descent datum is stated, inferred from the component geometry.
See `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`. -/

/-- **The triple overlap ideal** `I_i + I_j + I_k` (descent-formalization
construction, see the section note). -/
def tripleOverlapIdeal (I : Index → Ideal R) (i j k : Index) : Ideal R :=
  I i ⊔ I j ⊔ I k

/-- **The triple overlap base** `R / (I_i + I_j + I_k)` (descent-formalization
construction, see the section note). -/
abbrev tripleOverlapBase (I : Index → Ideal R) (i j k : Index) : Type u :=
  R ⧸ tripleOverlapIdeal I i j k

/-- The canonical quotient map `R → R / (I_i + I_j + I_k)`. -/
def tripleOverlapQuotient (I : Index → Ideal R) (i j k : Index) :
    R →+* tripleOverlapBase I i j k :=
  Ideal.Quotient.mk (tripleOverlapIdeal I i j k)

theorem overlapIdeal_le_tripleOverlapIdeal_left (I : Index → Ideal R) (i j k : Index) :
    overlapIdeal I i j ≤ tripleOverlapIdeal I i j k :=
  le_sup_left

theorem overlapIdeal_le_tripleOverlapIdeal_middle (I : Index → Ideal R) (i j k : Index) :
    overlapIdeal I i k ≤ tripleOverlapIdeal I i j k :=
  sup_le (le_sup_left.trans le_sup_left) le_sup_right

theorem overlapIdeal_le_tripleOverlapIdeal_right (I : Index → Ideal R) (i j k : Index) :
    overlapIdeal I j k ≤ tripleOverlapIdeal I i j k :=
  sup_le (le_sup_right.trans le_sup_left) le_sup_right

theorem ideal_le_tripleOverlapIdeal (I : Index → Ideal R) (i j k : Index) :
    I i ≤ tripleOverlapIdeal I i j k :=
  le_sup_left.trans le_sup_left

/-- Canonical map `R/I_i → R/(I_i+I_j+I_k)`, from the universal property. -/
def componentToTriple (I : Index → Ideal R) (i j k : Index) :
    componentBase I i →ₐ[R] tripleOverlapBase I i j k :=
  Ideal.Quotient.factorₐ R (ideal_le_tripleOverlapIdeal I i j k)

/-- Canonical map `R/(I_i+I_j) → R/(I_i+I_j+I_k)`. -/
def overlapToTripleLeft (I : Index → Ideal R) (i j k : Index) :
    overlapBase I i j →ₐ[R] tripleOverlapBase I i j k :=
  Ideal.Quotient.factorₐ R (overlapIdeal_le_tripleOverlapIdeal_left I i j k)

/-- Canonical map `R/(I_i+I_k) → R/(I_i+I_j+I_k)`. -/
def overlapToTripleMiddle (I : Index → Ideal R) (i j k : Index) :
    overlapBase I i k →ₐ[R] tripleOverlapBase I i j k :=
  Ideal.Quotient.factorₐ R (overlapIdeal_le_tripleOverlapIdeal_middle I i j k)

/-- Canonical map `R/(I_j+I_k) → R/(I_i+I_j+I_k)`. -/
def overlapToTripleRight (I : Index → Ideal R) (i j k : Index) :
    overlapBase I j k →ₐ[R] tripleOverlapBase I i j k :=
  Ideal.Quotient.factorₐ R (overlapIdeal_le_tripleOverlapIdeal_right I i j k)

/-- Triangle: `R/I_i → R/(I_i+I_j) → R/(I_i+I_j+I_k)` is the direct map. -/
theorem overlapToTripleLeft_comp_componentToOverlapLeft (I : Index → Ideal R) (i j k : Index) :
    (overlapToTripleLeft I i j k).comp (componentToOverlapLeft I i j)
      = componentToTriple I i j k := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I i) x
  rfl

/-- Triangle: `R/I_j → R/(I_i+I_j) → R/(I_i+I_j+I_k)` equals
`R/I_j → R/(I_j+I_k) → R/(I_i+I_j+I_k)`. -/
theorem overlapToTripleLeft_comp_componentToOverlapRight (I : Index → Ideal R) (i j k : Index) :
    (overlapToTripleLeft I i j k).comp (componentToOverlapRight I i j)
      = (overlapToTripleRight I i j k).comp (componentToOverlapLeft I j k) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I j) x
  rfl

/-- Triangle: `R/I_k → R/(I_i+I_k) → R/(I_i+I_j+I_k)` equals
`R/I_k → R/(I_j+I_k) → R/(I_i+I_j+I_k)`. -/
theorem overlapToTripleMiddle_comp_componentToOverlapRight (I : Index → Ideal R) (i j k : Index) :
    (overlapToTripleMiddle I i j k).comp (componentToOverlapRight I i k)
      = (overlapToTripleRight I i j k).comp (componentToOverlapRight I j k) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I k) x
  rfl

/-- Triangle: `R/I_i → R/(I_i+I_k) → R/(I_i+I_j+I_k)` is the direct map. -/
theorem overlapToTripleMiddle_comp_componentToOverlapLeft (I : Index → Ideal R) (i j k : Index) :
    (overlapToTripleMiddle I i j k).comp (componentToOverlapLeft I i k)
      = componentToTriple I i j k := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I i) x
  rfl

/-- The triple overlap quotient factors through every pairwise overlap. -/
theorem overlapToTripleLeft_comp_overlapQuotient (I : Index → Ideal R) (i j k : Index) :
    ((overlapToTripleLeft I i j k).toRingHom).comp (overlapQuotient I i j)
      = tripleOverlapQuotient I i j k :=
  rfl

end QuotientBaseGeometry
/-! ## Anti-collapse example

The point of this section is to make it impossible to believe that the four
rings `R`, `R/I₁`, `R/I₂`, `R/(I₁+I₂)` are "the same ring up to harmless
identification".  In `R = ℚ[x, y]` with `I₁ = (x)`, `I₂ = (y)`:

```text
R = ℚ[x,y]      R/I₁ ≅ ℚ[y]      R/I₂ ≅ ℚ[x]      R/(I₁+I₂) ≅ ℚ
```

all four are nonzero and pairwise distinct as quotients of `R`, and each
transition map genuinely kills something. -/

namespace QuotientBaseAntiCollapse

open QuotientBaseGeometry MvPolynomial

/-- The example base ring `ℚ[x, y]`. -/
abbrev R2 : Type := MvPolynomial (Fin 2) ℚ

/-- The example chart ideal `I₁ = (x)`. -/
noncomputable def xIdeal : Ideal R2 := Ideal.span {X 0}

/-- The example chart ideal `I₂ = (y)`. -/
noncomputable def yIdeal : Ideal R2 := Ideal.span {X 1}

/-- The two chart ideals as a family indexed by `Fin 2`, so that the generic
quotient-base layer applies verbatim. -/
noncomputable def exampleFamily : Fin 2 → Ideal R2 := ![xIdeal, yIdeal]

@[simp] theorem exampleFamily_zero : exampleFamily 0 = xIdeal := rfl

@[simp] theorem exampleFamily_one : exampleFamily 1 = yIdeal := rfl

/-- Evaluation `x ↦ 0, y ↦ 1`, used to separate `y` from the ideal `(x)`. -/
noncomputable def evalX0 : R2 →+* ℚ := eval (fun i : Fin 2 => if i = 0 then (0 : ℚ) else 1)

/-- Evaluation `x ↦ 1, y ↦ 0`, used to separate `x` from the ideal `(y)`. -/
noncomputable def evalX1 : R2 →+* ℚ := eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)

/-- Evaluation at the origin, used to show `R/(I₁+I₂)` is nonzero. -/
noncomputable def evalOrigin : R2 →+* ℚ := eval (fun _ : Fin 2 => (0 : ℚ))

/-- `y ∉ (x)`: the component base `R/I₁` still sees the second variable. -/
theorem X_one_notMem_xIdeal : (X 1 : R2) ∉ xIdeal := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have := congrArg evalX0 hc
  simp [evalX0, eval_X] at this

/-- `x ∉ (y)`: the component base `R/I₂` still sees the first variable. -/
theorem X_zero_notMem_yIdeal : (X 0 : R2) ∉ yIdeal := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have := congrArg evalX1 hc
  simp [evalX1, eval_X] at this

/-- `1 ∉ (x) + (y)`: the overlap base `R/(I₁+I₂) ≅ ℚ` is a nonzero ring. -/
theorem one_notMem_overlapIdeal : (1 : R2) ∉ overlapIdeal exampleFamily 0 1 := by
  have hx : (X 0 : R2) ∈ RingHom.ker evalOrigin := by
    simp [RingHom.mem_ker, evalOrigin]
  have hy : (X 1 : R2) ∈ RingHom.ker evalOrigin := by
    simp [RingHom.mem_ker, evalOrigin]
  have hle : overlapIdeal exampleFamily 0 1 ≤ RingHom.ker evalOrigin :=
    sup_le (by simpa [xIdeal, Ideal.span_le, Set.singleton_subset_iff] using! hx)
      (by simpa [yIdeal, Ideal.span_le, Set.singleton_subset_iff] using! hy)
  intro h
  have h1 : evalOrigin 1 = 0 := hle h
  simp [evalOrigin] at h1

/-- The two chart ideals are different, so `R/I₁` and `R/I₂` are different
quotients of `R`. -/
theorem xIdeal_ne_yIdeal : xIdeal ≠ yIdeal := fun h => by
  exact X_one_notMem_xIdeal (h ▸ Ideal.subset_span (Set.mem_singleton _))

/-- `I₁ ≠ ⊥`: the component base `R/I₁` is a proper quotient of `R`. -/
theorem xIdeal_ne_bot : xIdeal ≠ (⊥ : Ideal R2) := fun h => by
  have hx : (X 0 : R2) ∈ xIdeal := Ideal.subset_span (Set.mem_singleton _)
  rw [h] at hx
  exact (X_ne_zero (0 : Fin 2)) (Ideal.mem_bot.1 hx)

/-- `I₁ + I₂ ≠ I₁`: the overlap base is a proper quotient of the first
component base. -/
theorem overlapIdeal_ne_xIdeal : overlapIdeal exampleFamily 0 1 ≠ xIdeal := fun h => by
  have hy : (X 1 : R2) ∈ overlapIdeal exampleFamily 0 1 :=
    le_overlapIdeal_right exampleFamily 0 1 (Ideal.subset_span (Set.mem_singleton _))
  exact X_one_notMem_xIdeal (h ▸ hy)

/-- `I₁ + I₂ ≠ I₂`: the overlap base is a proper quotient of the second
component base. -/
theorem overlapIdeal_ne_yIdeal : overlapIdeal exampleFamily 0 1 ≠ yIdeal := fun h => by
  have hx : (X 0 : R2) ∈ overlapIdeal exampleFamily 0 1 :=
    le_overlapIdeal_left exampleFamily 0 1 (Ideal.subset_span (Set.mem_singleton _))
  exact X_zero_notMem_yIdeal (h ▸ hx)

/-- `I₁ + I₂ ≠ ⊤`: the overlap base does not collapse to the zero ring. -/
theorem overlapIdeal_ne_top : overlapIdeal exampleFamily 0 1 ≠ (⊤ : Ideal R2) := fun h =>
  one_notMem_overlapIdeal (h ▸ Submodule.mem_top)

/-- The first component base is a nonzero ring. -/
instance : Nontrivial (componentBase exampleFamily 0) :=
  Ideal.Quotient.nontrivial_iff.2 (by
    intro h
    exact overlapIdeal_ne_top (le_antisymm le_top (h ▸ le_overlapIdeal_left exampleFamily 0 1)))

/-- The overlap base is a nonzero ring. -/
instance : Nontrivial (overlapBase exampleFamily 0 1) :=
  Ideal.Quotient.nontrivial_iff.2 overlapIdeal_ne_top

/-- **`R` does not collapse onto `R/I₁`:** the quotient map kills `x ≠ 0`. -/
theorem componentQuotient_not_injective :
    ¬ Function.Injective (QuotientBaseGeometry.componentQuotient exampleFamily 0) := by
  intro hinj
  have hmem : (X 0 : R2) ∈ exampleFamily 0 := by
    rw [exampleFamily_zero, xIdeal]
    exact Ideal.subset_span (Set.mem_singleton _)
  have h0 : QuotientBaseGeometry.componentQuotient exampleFamily 0 (X 0) = 0 :=
    (componentQuotient_eq_zero_iff exampleFamily 0 _).2 hmem
  exact (X_ne_zero (0 : Fin 2)) (hinj (h0.trans (map_zero _).symm))

/-- **`R/I₁` does not collapse onto `R/(I₁+I₂)`:** the restriction map kills the
class of `y`, which is nonzero in `R/I₁`. -/
theorem componentToOverlapLeft_not_injective :
    ¬ Function.Injective (componentToOverlapLeft exampleFamily 0 1) := by
  intro hinj
  have hy : (X 1 : R2) ∈ overlapIdeal exampleFamily 0 1 := by
    refine le_overlapIdeal_right exampleFamily 0 1 ?_
    rw [exampleFamily_one, yIdeal]
    exact Ideal.subset_span (Set.mem_singleton _)
  have h1 : componentToOverlapLeft exampleFamily 0 1
      (QuotientBaseGeometry.componentQuotient exampleFamily 0 (X 1)) = 0 := by
    rw [componentToOverlapLeft_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hy
  have h2 := hinj (h1.trans (map_zero _).symm)
  have hmem : (X 1 : R2) ∈ exampleFamily 0 :=
    (componentQuotient_eq_zero_iff exampleFamily 0 _).1 h2
  rw [exampleFamily_zero] at hmem
  exact X_one_notMem_xIdeal hmem

/-- **Summary of the anti-collapse example.**  The four rings `R`, `R/I₁`,
`R/I₂`, `R/(I₁+I₂)` of the example are four *distinct* quotients of `R`: the
three ideals `I₁`, `I₂`, `I₁+I₂` are pairwise distinct, none of them is `⊥`,
and none of them is `⊤`, so none of the four rings is `R` itself and none is the
zero ring. -/
theorem antiCollapse_summary :
    xIdeal ≠ yIdeal ∧
    overlapIdeal exampleFamily 0 1 ≠ xIdeal ∧
    overlapIdeal exampleFamily 0 1 ≠ yIdeal ∧
    xIdeal ≠ (⊥ : Ideal R2) ∧
    overlapIdeal exampleFamily 0 1 ≠ (⊤ : Ideal R2) :=
  ⟨xIdeal_ne_yIdeal, overlapIdeal_ne_xIdeal, overlapIdeal_ne_yIdeal, xIdeal_ne_bot,
    overlapIdeal_ne_top⟩

end QuotientBaseAntiCollapse

end VasiuICM
