import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.PicardGroup
import RequestProject.Verified.KummerValuation

/-!
# The sectioned quadratic local argument (Va2 Lemma 6.8.1 / GST Cor. 8.2.3)
(protocol §5, §6; deliverables 7, 8, 9)

Vasiu's Lemma 6.8.1 starts from a degree-`2` generic cover and *derives* the
Kummer equation from the fact that `R[1/π] = W(𝐅)[[x₁,…,x_d]][1/π]` is a UFD.  The
argument (protocol §5):

1. a quadratic separable extension of `K = Frac(R)` is `K(√z)`;
2. étaleness of the generic cover after inverting `π` makes all horizontal prime
   valuations of `z` even;
3. after multiplying by a square, `z = u` or `z = π u` with `u ∈ Rˣ`
   (the **square-class normal form**);
4. the first case is étale;
5. in the second case the section produces `b² = π·(unit)` in `V`;
6. the verified valuation theorem `no_sqrt_unit_mul_uniformizer` rules this out.

This file provides:

* `quadratic_squareclass_normalForm` (Stage A, deliverable 8) — the square-class
  reduction over a UFD: if all prime valuations of `z` away from `(π)` are even,
  then `z = u·s²` or `z = π·u·s²`.  This is the new substantive target of step 3;
  it is **derived**, not assumed.
* `sectioned_second_case_contradiction` (Stage B) — the section contradiction of
  steps 5–6: a DVR element cannot satisfy `b² = π·(unit)`; a direct corollary of
  the verified `no_sqrt_unit_mul_uniformizer`.
* `SectionedQuadraticNormalizationData` (deliverable 7) — concrete data for the
  hypotheses of Lemma 6.8.1.
* `SectionedQuadraticNormalizationEtale` (deliverable 9) — the target conclusion
  `Algebra.Etale R E`, stated as an explicit interface pending Stage C
  (power-series instantiation) and the full deduction; see the docstring.
-/

namespace VasiuICM.Verified

open scoped Classical
open Polynomial

/-
**A multiset all of whose element-multiplicities are even has square product**
(helper for Stage A).

If every element `x` occurs an even number of times in the multiset `m`, then
`m.prod` is a square.  (Pair up the occurrences: `m = n + n` with
`n = m.dedup.bind (fun x => replicate (count x / 2) x)`, so
`m.prod = n.prod ^ 2`.)
-/
theorem even_counts_prod_isSquare {M : Type*} [CommMonoid M] (m : Multiset M)
    (h : ∀ x, Even (Multiset.count x m)) : ∃ t : M, m.prod = t ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t : Multiset M, m = t + t := by
    use m.dedup.bind (fun x => Multiset.replicate (Multiset.count x m / 2) x);
    ext x; simp +decide [ Multiset.count_bind, Multiset.count_replicate ] ;
    rw [ ← two_mul, Multiset.sum_map_eq_nsmul_single x ] <;> simp +contextual;
    by_cases hx : x ∈ m <;> simp_all +decide;
    rw [ Nat.mul_div_cancel' ( even_iff_two_dvd.mp ( h x ) ) ];
  exact ⟨ t.prod, by rw [ ht, Multiset.prod_add, pow_two ] ⟩

/-- **A product of associates of `π` is `π^k` times a unit** (helper for Stage A).

If every element of the multiset `m` is `π` times a unit, then `m.prod = π^k · u`
for `k = m.card` and some unit `u` (bookkeeping the collected units). -/
theorem prod_eq_pow_mul_unit_of_forall_assoc {R : Type*} [CommMonoid R] {π : R}
    (m : Multiset R) (hm : ∀ y ∈ m, ∃ w : Rˣ, y = π * w) :
    ∃ (k : ℕ) (u : Rˣ), m.prod = π ^ k * u := by
  induction m using Multiset.induction with
  | empty => exact ⟨0, 1, by simp⟩
  | cons a m ih =>
    obtain ⟨w, hw⟩ := hm a (Multiset.mem_cons_self a m)
    obtain ⟨k, u, hku⟩ := ih (fun y hy => hm y (Multiset.mem_cons_of_mem hy))
    refine ⟨k + 1, w * u, ?_⟩
    rw [Multiset.prod_cons, hw, hku, Units.val_mul, pow_succ]
    ac_rfl

/-- **Even multiplicities away from `π` on the non-`π` normalized factors**
(helper for Stage A).

Under the "unramified away from `(π)`" hypothesis `hram` (every prime `q` not
associate to `π` has even multiplicity in `z`), every element of the multiset of
normalized factors of `z` that is *not* associate to `π` occurs an even number of
times.  This is the bridge from the multiplicity hypothesis to the count in
`normalizedFactors`, via `emultiplicity_eq_count_normalizedFactors`. -/
theorem squareclass_rest_even_counts
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] {π z : R} (hz : z ≠ 0)
    (hram : ∀ q : R, Prime q → ¬ Associated q π → Even (multiplicity q z)) :
    ∀ x, Even (Multiset.count x
      ((UniqueFactorizationMonoid.normalizedFactors z).filter (fun y => ¬ Associated y π))) := by
  intro x
  by_cases hxr : x ∈ (UniqueFactorizationMonoid.normalizedFactors z).filter (fun y => ¬ Associated y π)
  · obtain ⟨hxnf, hxπ⟩ := Multiset.mem_filter.1 hxr
    rw [Multiset.count_filter, if_pos hxπ]
    have hxirr : Irreducible x := UniqueFactorizationMonoid.irreducible_of_normalized_factor x hxnf
    have hxnorm : normalize x = x := UniqueFactorizationMonoid.normalize_normalized_factor x hxnf
    have hbridge : multiplicity x z = (UniqueFactorizationMonoid.normalizedFactors z).count (normalize x) :=
      multiplicity_eq_of_emultiplicity_eq_some
        (UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hxirr hz)
    rw [hxnorm] at hbridge
    rw [← hbridge]
    exact hram x (UniqueFactorizationMonoid.irreducible_iff_prime.1 hxirr) hxπ
  · rw [Multiset.count_eq_zero.2 hxr]; exact ⟨0, rfl⟩

/-- **Stage A: square-class normal form over a UFD** (protocol §5 step 3,
protocol §6 Stage A, deliverable 8).

Let `R` be a UFD (an integral domain that is a `UniqueFactorizationMonoid`), let
`π` be a prime of `R`, and let `z ≠ 0`.  If the multiplicity of every prime `q`
not associate to `π` in `z` is **even** (the "no ramification away from `(π)`"
condition, phrased as even horizontal prime valuations), then `z` lies in one of
the two square classes represented by a unit or by `π · unit`:

`∃ (u : Rˣ) (s : R), z = u·s²  ∨  z = π·u·s²`.

This is Vasiu's square-class/UFD reduction — the substantive new step 3 — derived
rather than assumed.

The hypothesis `hπ : Prime π` is the intended setting requested for Stage A; the
square-class reduction itself holds for any `π` and does not consume `hπ`. -/
theorem quadratic_squareclass_normalForm
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {π : R} (hπ : Prime π)
    {z : R} (hz : z ≠ 0)
    (hram : ∀ q : R, Prime q → ¬ Associated q π → Even (multiplicity q z)) :
    ∃ (u : Rˣ) (s : R), z = u * s ^ 2 ∨ z = π * u * s ^ 2 := by
  classical
  letI : NormalizationMonoid R :=
    UniqueFactorizationMonoid.normalizationMonoid.toNormalizationMonoid
  set nf := UniqueFactorizationMonoid.normalizedFactors z
  have hsplit : nf.filter (fun x => Associated x π) + nf.filter (fun x => ¬ Associated x π) = nf :=
    Multiset.filter_add_not _ nf
  obtain ⟨s, hs⟩ := even_counts_prod_isSquare (nf.filter (fun x => ¬ Associated x π))
      (squareclass_rest_even_counts hz hram)
  obtain ⟨k, u₁, hpi⟩ := prod_eq_pow_mul_unit_of_forall_assoc (π := π)
      (nf.filter (fun x => Associated x π)) (by
        intro y hy
        obtain ⟨hynf, hyπ⟩ := Multiset.mem_filter.1 hy
        obtain ⟨v, hv⟩ := hyπ
        exact ⟨v⁻¹, by rw [← hv, mul_assoc]; simp⟩)
  obtain ⟨U₀, hU₀⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hz
  have hprodsplit : nf.prod = (nf.filter (fun x => Associated x π)).prod
      * (nf.filter (fun x => ¬ Associated x π)).prod := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.prod_add]
  have hz_eq : z = π ^ k * (↑(u₁ * U₀) : R) * s ^ 2 := by
    rw [← hU₀, hprodsplit, hpi, hs]; push_cast; ring
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exact ⟨u₁ * U₀, π ^ j * s, Or.inl (by rw [hz_eq]; ring)⟩
  · exact ⟨u₁ * U₀, π ^ j * s, Or.inr (by rw [hz_eq]; ring)⟩

/-- **Stage B: the section contradiction** (protocol §5 steps 5–6).

Over a discrete valuation ring `V` with uniformizer `π` (irreducible), no element
`b` satisfies `b² = π·u` for a unit `u`.  This is exactly the obstruction the
section produces in the "second case" `z = π·u`, and it is a direct corollary of
the verified valuation theorem `no_sqrt_unit_mul_uniformizer` (parity of the
valuation). -/
theorem sectioned_second_case_contradiction
    {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {π u : V} (hπ : Irreducible π) (hu : IsUnit u) (b : V) :
    b ^ 2 ≠ π * u := by
  intro h
  exact no_sqrt_unit_mul_uniformizer hπ hu ⟨b, by rw [h]; ring⟩

/-! ## Fraction-field square classes and the actual quadratic generic fibre

The remainder of this file upgrades the Stage A / Stage B skeleton to the
source-faithful statement of Vasiu's local lemma: it works with the *actual*
generic quadratic extension `Frac(E) = Frac(R)(√z)` and *derives* the section
contradiction from an `R`-algebra section `E → V`, rather than assuming a
solution `b ∈ V` by hand. -/

/-
**Denominator clearing in the fraction field** (protocol §5; deliverable 4).

Any nonzero `z ∈ Frac(R)` can be written as `z = (algebraMap R _ z₀) · s²` with
`z₀ ∈ R` nonzero and `s ∈ Frac(R)` nonzero.  Concretely, writing `z = a/b`
(`a, b ∈ R`, `b ≠ 0`), one has `z = a·b · (1/b)²`, so `z₀ = a·b` and `s = 1/b`.
This produces the *integral* square-class representative `z₀` on which the UFD
square-class lemma `quadratic_squareclass_normalForm` operates.
-/
theorem fractionRing_squareRepresentative
    {R : Type*} [CommRing R] [IsDomain R]
    (z : FractionRing R) (hz : z ≠ 0) :
    ∃ (z₀ : R) (s : FractionRing R),
      z₀ ≠ 0 ∧ s ≠ 0 ∧
      z = algebraMap R (FractionRing R) z₀ * s ^ 2 := by
  obtain ⟨x, y, hx, hy, h⟩ : ∃ x y : R, y ≠ 0 ∧ (algebraMap R (FractionRing R) x) / (algebraMap R (FractionRing R) y) = z := by
    obtain ⟨ x, y, hx, hy, rfl ⟩ := IsLocalization.mk'_surjective ( nonZeroDivisors R ) z;
    aesop;
  refine' ⟨ x * y, ( algebraMap R ( FractionRing R ) y ) ⁻¹, _, _, _ ⟩ <;> simp_all +decide [ div_eq_mul_inv, mul_assoc, sq ]

/-- **Horizontal-even multiplicity condition** (protocol §5–6).

The concrete "even horizontal valuations" hypothesis on an integral element
`z₀ ∈ R` away from the vertical prime `π`: every prime `q` of `R` not associate
to `π` divides `z₀` to an even multiplicity.  This is exactly the hypothesis
consumed by `quadratic_squareclass_normalForm`. -/
def HorizontalEvenMultiplicity {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (z₀ π : R) : Prop :=
  ∀ q : R, Prime q → ¬ Associated q π → Even (multiplicity q z₀)

section GenericFibre

variable {R E : Type*} [CommRing R] [IsDomain R] [CommRing E] [IsDomain E]
  [Algebra R E] [FaithfulSMul R E]

/-- **The induced algebra `Frac(R) → Frac(E)`** (protocol §4, deliverable 3).

Because `R → E` is injective (`FaithfulSMul R E`) and `E → Frac(E)` is injective,
the composite `R → Frac(E)` is injective, so it extends to a field homomorphism
`Frac(R) → Frac(E)`.  This supplies the induced fraction-field algebra structure
required to phrase the generic quadratic extension. -/
noncomputable instance fractionRingAlgebra :
    Algebra (FractionRing R) (FractionRing E) :=
  FractionRing.liftAlgebra R (FractionRing E)

instance fractionRingScalarTower :
    IsScalarTower R (FractionRing R) (FractionRing E) :=
  FractionRing.isScalarTower_liftAlgebra R (FractionRing E)

/-- **Actual generic quadratic-fibre data** (protocol §4; deliverable 3).

Source-faithful description of the generic quadratic extension
`Frac(E) = Frac(R)(√z)`:

* `z : Frac(R)`, nonzero;
* `root : Frac(E)` with `root² = z` (`root_sq`);
* `root` generates `Frac(E)` over `Frac(R)` (`generates`).

The fraction field of `E` is thus *actually* generated by a square root of `z`;
it does not merely contain an unrelated element satisfying a square equation. -/
structure QuadraticGenericFiberData where
  /-- The square class `z ∈ Frac(R)`. -/
  z : FractionRing R
  /-- `z` is nonzero. -/
  z_ne_zero : z ≠ 0
  /-- The quadratic generator `√z ∈ Frac(E)`. -/
  root : FractionRing E
  /-- `root² = z` (identified via the induced map `Frac(R) → Frac(E)`). -/
  root_sq : root ^ 2 = algebraMap (FractionRing R) (FractionRing E) z
  /-- `root` generates `Frac(E)` over `Frac(R)`: `Frac(E) = Frac(R)(√z)`. -/
  generates : Algebra.adjoin (FractionRing R) {root} = ⊤

/-- **The integral square-class representative of the generic fibre** (protocol §5).

Applying `fractionRing_squareRepresentative` to `z`, this is the chosen integral
element `z₀ ∈ R` with `z = z₀ · s²` for some `s ∈ Frac(R)`.  The horizontal parity
hypothesis of Vasiu's argument is imposed on this `z₀`, not on the fraction `z`. -/
noncomputable def QuadraticGenericFiberData.integralRepresentative
    (Q : QuadraticGenericFiberData (R := R) (E := E)) : R :=
  (fractionRing_squareRepresentative Q.z Q.z_ne_zero).choose

/-- **Defining property of `integralRepresentative`.** There is a nonzero
`s ∈ Frac(R)` with `z = (algebraMap R _ integralRepresentative) · s²`, and the
representative is nonzero. -/
theorem QuadraticGenericFiberData.integralRepresentative_spec
    (Q : QuadraticGenericFiberData (R := R) (E := E)) :
    ∃ s : FractionRing R,
      Q.integralRepresentative ≠ 0 ∧ s ≠ 0 ∧
      Q.z = algebraMap R (FractionRing R) Q.integralRepresentative * s ^ 2 :=
  (fractionRing_squareRepresentative Q.z Q.z_ne_zero).choose_spec

end GenericFibre

/-
**Fraction-field square-class normal form** (protocol §5 step 3; deliverable 5).

Combining denominator clearing (`fractionRing_squareRepresentative`) with the UFD
square-class lemma (`quadratic_squareclass_normalForm`): if the integral
representative `z₀` of the generic square class has even horizontal multiplicities
away from the vertical prime `π`, then in `Frac(R)`,

`z ∼ u`  or  `z ∼ π·u`   modulo squares (`u ∈ Rˣ`).

This is the source-faithful `Frac(R)^{×}/Frac(R)^{×2}` dichotomy `z ∼ u` or
`z ∼ π u`.
-/
theorem fractionField_quadratic_squareclass_normalForm
    {R E : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    {π : R} (hπ : Prime π)
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    (hHorizontalEven : HorizontalEvenMultiplicity Q.integralRepresentative π) :
    ∃ (u : Rˣ) (s : FractionRing R),
      Q.z = algebraMap R (FractionRing R) u * s ^ 2 ∨
      Q.z = algebraMap R (FractionRing R) (π * u) * s ^ 2 := by
  obtain ⟨ u, hu ⟩ := Q.integralRepresentative_spec;
  obtain ⟨ u', s', hs' ⟩ := quadratic_squareclass_normalForm hπ hu.1 hHorizontalEven;
  use u', u * algebraMap R (FractionRing R) s';
  grind

section AdjustedRoot

variable {R E : Type*} [CommRing R] [IsDomain R] [CommRing E] [IsDomain E]
  [Algebra R E] [FaithfulSMul R E]

/-
**Construction of the adjusted root in `Frac(E)`** (protocol §7; deliverable 6).

Given the generic quadratic data with `root² = z` and a square-class presentation
`z = (algebraMap R _ c) · s²` (`s ≠ 0`), the *adjusted root* `t = root / s`
satisfies `t² = c` inside `Frac(E)`.  Written through `Frac(E) = Frac(E)` and the
scalar towers, `t² = algebraMap E (Frac E) (algebraMap R E c)`.

Applied with `c = π·u` this is Vasiu's `t² = π u`; with `c = u` it is the
unramified `t² = u`.
-/
theorem exists_adjustedRoot
    (Q : QuadraticGenericFiberData (R := R) (E := E))
    {c : R} {s : FractionRing R} (hs : s ≠ 0)
    (hz : Q.z = algebraMap R (FractionRing R) c * s ^ 2) :
    ∃ t : FractionRing E,
      t ^ 2 = algebraMap E (FractionRing E) (algebraMap R E c) := by
  refine' ⟨ Q.root * ( algebraMap ( FractionRing R ) ( FractionRing E ) s ) ⁻¹, _ ⟩;
  rw [ mul_pow, inv_pow, ← div_eq_mul_inv, div_eq_iff ];
  · convert congr_arg ( algebraMap ( FractionRing R ) ( FractionRing E ) ) hz using 1;
    · exact Q.root_sq;
    · simp +decide [ ← IsScalarTower.algebraMap_apply ];
  · simp +decide [ hs ]

end AdjustedRoot

/-
**The adjusted root lies in the normalization** (protocol §8; deliverable 7).

If `E` is integrally closed and `t ∈ Frac(E)` satisfies `t² = c` for some `c ∈ E`,
then `t` is a root of the monic polynomial `X² - c`, hence integral over `E`;
since `E` is integrally closed in `Frac(E)`, `t` is the image of an element of
`E`.  This is the central normality step: the generic square root becomes an
actual integral element of the normalization.
-/
theorem adjustedRoot_mem_normalization
    {E : Type*} [CommRing E] [IsDomain E] [IsIntegrallyClosed E]
    {t : FractionRing E} {c : E} (ht : t ^ 2 = algebraMap E (FractionRing E) c) :
    ∃ e : E, algebraMap E (FractionRing E) e = t := by
  convert IsIntegrallyClosed.isIntegral_iff.mp _;
  · infer_instance;
  · infer_instance;
  · refine' ⟨ Polynomial.X ^ 2 - Polynomial.C c, _, _ ⟩;
    · erw [ Polynomial.Monic, Polynomial.leadingCoeff_X_pow_sub_C ] ; norm_num;
    · simp +decide [ ht ]

/-- **Actual sectioned quadratic normalization data** (protocol §10; deliverable 10).

The precise hypotheses of Vasiu's local lemma:

* `V` is a DVR (base ring, e.g. `W(𝐅)`), `R` a UFD `V`-free algebra, `E/R` finite
  normal (`finite`, `normalE`);
* `uniformizerR ∈ R` is a prime whose image in `V` is a uniformizer
  (`uniformizerR_prime`, `uniformizer_irreducible`, `uniformizer_maps`);
* `sec : E →ₐ[R] V` is an `R`-algebra section;
* `genericQuadratic` is the *actual* generic quadratic extension
  `Frac(E) = Frac(R)(√z)`;
* `horizontalEven` records that the integral representative of `z` has even
  horizontal multiplicities away from `uniformizerR`.

No étaleness field is included: that is the conclusion, not a hypothesis. -/
structure ActualSectionedQuadraticNormalizationData
    (V R E : Type*)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E]
    [Algebra R V] [Algebra R E] [FaithfulSMul R E] where
  /-- The vertical prime of `R`. -/
  uniformizerR : R
  /-- `uniformizerR` is prime. -/
  uniformizerR_prime : Prime uniformizerR
  /-- Its image in `V` is a uniformizer (irreducible). -/
  uniformizer_irreducible : Irreducible (algebraMap R V uniformizerR)
  /-- `E` is module-finite over `R`. -/
  finite : Module.Finite R E
  /-- `E` is normal (integrally closed). -/
  normalE : IsIntegrallyClosed E
  /-- The `R`-algebra section `E → V`. -/
  sec : E →ₐ[R] V
  /-- The actual generic quadratic extension `Frac(E) = Frac(R)(√z)`. -/
  genericQuadratic : QuadraticGenericFiberData (R := R) (E := E)
  /-- Even horizontal multiplicities of the square-class representative. -/
  horizontalEven :
    HorizontalEvenMultiplicity genericQuadratic.integralRepresentative uniformizerR

namespace ActualSectionedQuadraticNormalizationData

variable {V R E : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [CommRing E] [IsDomain E]
  [Algebra R V] [Algebra R E] [FaithfulSMul R E]

/-- **The vertical square-class case** (protocol §9).

The assertion that the generic square class `z` lies in the *ramified* class
`π·u` modulo `Frac(R)^{×2}`: `z = (algebraMap R _ (uniformizerR · u)) · s²`. -/
def verticalSquareclassCase (D : ActualSectionedQuadraticNormalizationData V R E) :
    Prop :=
  ∃ (u : Rˣ) (s : FractionRing R),
    D.genericQuadratic.z =
      algebraMap R (FractionRing R) (D.uniformizerR * u) * s ^ 2

/-
**The section rules out the vertical square class** (protocol §9; deliverable 9).

From the `R`-algebra section `E → V` alone (no element `b ∈ V` is supplied by
hand), the ramified square class `z ∼ π·u` is impossible.  The proof:

1. from `verticalSquareclassCase`, `z = (π·u)·s²` with `s ≠ 0`;
2. `exists_adjustedRoot` gives `t ∈ Frac(E)` with `t² = π·u`;
3. `adjustedRoot_mem_normalization` pulls `t` to `e ∈ E` with `e² = π·u`;
4. applying the section, `sec(e)² = π_V · (unit)` in the DVR `V`;
5. `sectioned_second_case_contradiction` (the valuation-parity obstruction)
   closes the contradiction.
-/
theorem section_rules_out_vertical_squareclass
    (D : ActualSectionedQuadraticNormalizationData V R E) :
    ¬ D.verticalSquareclassCase := by
  rintro ⟨ u, s, hz ⟩;
  -- Set `haveI := D.normalE` so `IsIntegrallyClosed E` is available. Apply `exists_adjustedRoot D.genericQuadratic (c := D.uniformizerR * u) hs hz` to get `t : FractionRing E` with `ht : t^2 = algebraMap E (FractionRing E) (algebraMap R E (D.uniformizerR * u))`. Apply `adjustedRoot_mem_normalization ht` to get `e : E` with `he : algebraMap E (FractionRing E) e = t`.
  obtain ⟨t, ht⟩ : ∃ t : FractionRing E, t ^ 2 = algebraMap E (FractionRing E) (algebraMap R E (D.uniformizerR * u)) := by
    obtain ⟨t, ht⟩ := exists_adjustedRoot D.genericQuadratic (by
    intro hs_zero; simp_all +decide [ D.genericQuadratic.z_ne_zero ] ;) hz;
    use t
  obtain ⟨e, he⟩ : ∃ e : E, algebraMap E (FractionRing E) e = t := by
    convert adjustedRoot_mem_normalization ht;
    exact D.normalE;
  -- Then `algebraMap E (FractionRing E) (e^2) = (algebraMap E (FractionRing E) e)^2 = t^2 = algebraMap E (FractionRing E) (algebraMap R E (D.uniformizerR * u))` (use `map_pow`, `he`, `ht`). Since `algebraMap E (FractionRing E)` is injective (`IsFractionRing.injective E (FractionRing E)`), `e^2 = algebraMap R E (D.uniformizerR * u)`.
  have he_sq : e ^ 2 = algebraMap R E (D.uniformizerR * u) := by
    exact ( IsFractionRing.injective E ( FractionRing E ) ) ( by aesop );
  convert sectioned_second_case_contradiction D.uniformizer_irreducible ( IsUnit.map ( algebraMap R V ) u.isUnit ) ( D.sec e ) _ using 1;
  convert congr_arg ( D.sec ) he_sq using 1 <;> simp +decide [ map_mul, map_pow ]

/-
**Main target: the ramified case is impossible** (protocol §11; deliverable 10).

For actual sectioned quadratic normalization data, the generic square class `z`
lies in the *unit* class: `z = (algebraMap R _ u) · s²` with `u ∈ Rˣ`.  Equivalently
the vertical (ramified) class `π·u` is excluded.

Proof: the fraction-field dichotomy `fractionField_quadratic_squareclass_normalForm`
gives `z ∼ u` or `z ∼ π·u`; the second is exactly `verticalSquareclassCase`, ruled
out by `section_rules_out_vertical_squareclass`.
-/
theorem sectioned_quadratic_squareclass_is_unramified
    (D : ActualSectionedQuadraticNormalizationData V R E) :
    ∃ (u : Rˣ) (s : FractionRing R),
      D.genericQuadratic.z = algebraMap R (FractionRing R) u * s ^ 2 := by
  have := @fractionField_quadratic_squareclass_normalForm;
  exact this D.uniformizerR_prime D.genericQuadratic D.horizontalEven |> fun ⟨ u, s, h ⟩ => h.elim ( fun h => ⟨ u, s, h ⟩ ) fun h => False.elim ( D.section_rules_out_vertical_squareclass ⟨ u, s, h ⟩ )

end ActualSectionedQuadraticNormalizationData

end VasiuICM.Verified
namespace VasiuICM.Verified

/-
**Transport of quadratic generic-fibre data across a target algebra
equivalence.**  This is the target-invariance used when the selected factor of a
relative adjacent tensor algebra is identified with the independently selected
next stage.
-/
noncomputable def QuadraticGenericFiberData.transportTargetEquiv
    {R E F : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    [CommRing F] [IsDomain F] [Algebra R F] [FaithfulSMul R F]
    (Q : QuadraticGenericFiberData (R := R) (E := E)) (e : E ≃ₐ[R] F) :
    QuadraticGenericFiberData (R := R) (E := F) := by
  let eFrac : FractionRing E ≃ₐ[FractionRing R] FractionRing F :=
    IsFractionRing.fieldEquivOfAlgEquiv
      (FractionRing R) (FractionRing E) (FractionRing F) e
  refine {
    z := Q.z
    z_ne_zero := Q.z_ne_zero
    root := eFrac Q.root
    root_sq := by
      calc
        eFrac Q.root ^ 2 = eFrac (Q.root ^ 2) := (map_pow eFrac Q.root 2).symm
        _ = eFrac (algebraMap (FractionRing R) (FractionRing E) Q.z) :=
          congrArg eFrac Q.root_sq
        _ = algebraMap (FractionRing R) (FractionRing F) Q.z := eFrac.commutes Q.z
    generates := by
      have himage : eFrac.toAlgHom '' ({Q.root} : Set (FractionRing E)) =
          {eFrac Q.root} := by
        ext x
        simp
      rw [← himage, Algebra.adjoin_image (FractionRing R) eFrac.toAlgHom, Q.generates]
      apply top_unique
      intro x hx
      obtain ⟨y, rfl⟩ := eFrac.surjective x
      exact ⟨y, trivial, rfl⟩ }

end VasiuICM.Verified