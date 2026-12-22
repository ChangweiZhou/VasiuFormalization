import Mathlib.RingTheory.Henselian
import RequestProject.Verified.SectionedQuadraticNormalization

/-!
# Square-root generator from an order-two field automorphism (protocol §13)

This file provides the *algebraic core* of Phase III of the going-up program
(`Va2_2003.tex` §6.8 / `GST_src/ST.tex` §8.2): if an order-two `K`-algebra
automorphism `σ` of a field `L` has fixed field exactly `K` and acts
nontrivially, and `2 ≠ 0` in `K`, then `L = K(t)` for some `t` with `σ t = -t`
and `t² ∈ K`.  This is exactly the data needed to build a quadratic generic
fibre `Frac(E) = Frac(R)(√z)` at each nontrivial adjacent stage of the tower.

We do **not** develop a general theory of quadratic field extensions; only this
single source-specific construction is formalized.

Main result: `exists_sqrtGenerator_of_orderTwo_aut`.
-/

namespace VasiuICM.Verified

/-
**Square-root generator from an order-two automorphism** (protocol §13).

Let `L/K` be a field extension with a `K`-algebra automorphism `σ : L ≃ₐ[K] L`
that is an involution (`hinv : σ (σ y) = y`) acting nontrivially (`hne`), whose
fixed elements all come from `K` (`hfix`, i.e. `L^{⟨σ⟩} = K`), with `2 ≠ 0` in
`K`.

Then there is a nonzero `t ∈ L` with:

* `σ t = -t`;
* `t² = algebraMap K L z` for some `z ∈ K` (so `t² ∈ K`);
* `t` generates `L` over `K`: `Algebra.adjoin K {t} = ⊤`.

Construction (source, §13): pick `x` with `σ x ≠ x` and set `t = x - σ x`; then
`σ t = -t` and `t² ∈ K`.  For arbitrary `y`, writing
`a = (y + σ y)/2`, `b = (y - σ y)/(2t)` gives `a, b ∈ K` and `y = a + b·t`,
so `L = K(t)`.  This supplies the `QuadraticGenericFiberData` at a nontrivial
adjacent stage.
-/
theorem exists_sqrtGenerator_of_orderTwo_aut
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L)
    (hinv : ∀ y : L, σ (σ y) = y)
    (hne : ∃ x : L, σ x ≠ x)
    (hfix : ∀ y : L, σ y = y → y ∈ (algebraMap K L).range)
    (h2 : (2 : K) ≠ 0) :
    ∃ t : L, σ t = -t ∧ t ≠ 0 ∧
      (∃ z : K, algebraMap K L z = t ^ 2) ∧
      Algebra.adjoin K {t} = ⊤ := by
  obtain ⟨ x, hx ⟩ := hne;
  refine' ⟨ x - σ x, _, _, _, _ ⟩ <;> norm_num [ hinv ];
  · exact sub_ne_zero_of_ne hx.symm;
  · obtain ⟨z, hz⟩ := hfix ((x - σ x) ^ 2) (by rw [map_pow, map_sub, hinv]; ring)
    exact ⟨z, hz⟩
  · -- Let $a = \frac{y + \sigma y}{2}$ and $b = \frac{y - \sigma y}{2t}$.
    have h_decomp : ∀ y : L, ∃ a b : K, y = algebraMap K L a + algebraMap K L b * (x - σ x) := by
      intro y
      obtain ⟨a, ha⟩ : ∃ a : K, (algebraMap K L) a = (y + σ y) / 2 := by
        apply hfix; simp +decide [ *, add_comm ] ; ring;
        erw [ show σ 2 = 2 from by erw [ map_ofNat ] ]
      obtain ⟨b, hb⟩ : ∃ b : K, (algebraMap K L) b = (y - σ y) / (2 * (x - σ x)) := by
        apply hfix;
        simp +decide [ hinv ];
        rw [ show σ 2 = 2 from by erw [ map_ofNat ] ] ; rw [ ← neg_div_neg_eq ] ; ring;
      by_cases h : x - σ x = 0 <;> simp_all +decide [ div_eq_mul_inv ];
      · exact False.elim ( hx ( sub_eq_zero.mp h ▸ rfl ) );
      · refine' ⟨ a, b, _ ⟩ ; rw [ ha, hb ] ; ring;
        field_simp [h]
        ring;
        by_cases h' : ( 2 : L ) = 0 <;> simp_all +decide [ mul_assoc ];
        exact absurd h' ( by erw [ show ( 2 : L ) = ( algebraMap K L ) 2 by simp +decide [ map_ofNat ] ] ; exact fun h'' => h2 <| by simpa using! ( algebraMap K L ).injective <| by simpa using! h'' );
    refine' eq_top_iff.mpr fun y hy => _;
    obtain ⟨ a, b, rfl ⟩ := h_decomp y; exact Subalgebra.add_mem _ ( Subalgebra.algebraMap_mem _ _ ) ( Subalgebra.mul_mem _ ( Subalgebra.algebraMap_mem _ _ ) ( Algebra.subset_adjoin ( by simp +decide ) ) ) ;

/-- **Trivial adjacent stage: the fixed field is everything** (protocol §14).

If an order-two `K`-algebra automorphism `σ` of `L` acts *trivially*
(`htriv : σ y = y` for all `y`) and has fixed field exactly `K` (`hfix`), then
`algebraMap K L` is surjective, i.e. `L = K`: the adjacent generic extension is
trivial. -/
theorem algebraMap_surjective_of_orderTwo_trivial
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (htriv : ∀ y : L, σ y = y)
    (hfix : ∀ y : L, σ y = y → y ∈ (algebraMap K L).range) :
    Function.Surjective (algebraMap K L) :=
  fun y => hfix y (htriv y)

/-- **Adjacent stage dichotomy: trivial or quadratic** (protocol §13–§14).

For an order-two `K`-algebra involution `σ` of a field `L` with fixed field
exactly `K` and `2 ≠ 0` in `K`, exactly one of the two source cases holds:

* the extension is **trivial** — `algebraMap K L` is surjective (`L = K`); or
* the extension is **quadratic** — there is a square-root generator `t` with
  `σ t = -t`, `t² ∈ K` and `L = K(t)`.

This is the case split feeding Phase IV: both alternatives yield étaleness of the
adjacent stage. -/
theorem orderTwo_trivial_or_sqrtGenerator
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L)
    (hinv : ∀ y : L, σ (σ y) = y)
    (hfix : ∀ y : L, σ y = y → y ∈ (algebraMap K L).range)
    (h2 : (2 : K) ≠ 0) :
    Function.Surjective (algebraMap K L) ∨
      ∃ t : L, σ t = -t ∧ t ≠ 0 ∧
        (∃ z : K, algebraMap K L z = t ^ 2) ∧
        Algebra.adjoin K {t} = ⊤ := by
  by_cases hne : ∃ x : L, σ x ≠ x
  · exact Or.inr (exists_sqrtGenerator_of_orderTwo_aut σ hinv hne hfix h2)
  · push_neg at hne
    exact Or.inl (algebraMap_surjective_of_orderTwo_trivial σ hne hfix)

section GenericFibreBridge

open scoped Pointwise

variable {R E : Type*} [CommRing R] [IsDomain R] [CommRing E] [IsDomain E]
  [Algebra R E] [FaithfulSMul R E]

/-- **Quadratic generic fibre from an order-two automorphism** (protocol §13,
downstream use).

Specialising `exists_sqrtGenerator_of_orderTwo_aut` to `K = Frac(R)`,
`L = Frac(E)`, an order-two `Frac(R)`-automorphism `σ` of `Frac(E)` with fixed
field exactly `Frac(R)` and acting nontrivially produces genuine
`QuadraticGenericFiberData`: the generic fibre `Frac(E) = Frac(R)(√z)`.  This is
the bridge that turns the abstract order-two quadratic core into the exact
verified data consumed by the sectioned quadratic étale theorem
(`sectioned_quadratic_normalization_isEtale`). -/
noncomputable def QuadraticGenericFiberData.ofOrderTwoAut
    (σ : FractionRing E ≃ₐ[FractionRing R] FractionRing E)
    (hinv : ∀ y : FractionRing E, σ (σ y) = y)
    (hne : ∃ x : FractionRing E, σ x ≠ x)
    (hfix : ∀ y : FractionRing E, σ y = y →
      y ∈ (algebraMap (FractionRing R) (FractionRing E)).range)
    (h2 : (2 : FractionRing R) ≠ 0) :
    QuadraticGenericFiberData (R := R) (E := E) :=
  let h := exists_sqrtGenerator_of_orderTwo_aut σ hinv hne hfix h2
  let hz := h.choose_spec.2.2.1
  { z := hz.choose
    z_ne_zero := by
      intro h0
      apply h.choose_spec.2.1
      have hzspec := hz.choose_spec
      rw [h0, map_zero] at hzspec
      exact pow_eq_zero_iff (by norm_num) |>.mp hzspec.symm
    root := h.choose
    root_sq := hz.choose_spec.symm
    generates := h.choose_spec.2.2.2 }

end GenericFibreBridge

end VasiuICM.Verified