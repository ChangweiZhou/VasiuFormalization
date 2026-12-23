import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import RequestProject.Concrete.LocalizedIntegers

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# Totally real number fields unramified at a prime

This file supplies the *field-theoretic* half of the Weil-restriction source
datum of Vasiu `math/0307098` §6.5.1.  After the product reduction, the source
writes a simple adjoint group as

```text
G = Res_{F/ℚ} G^s,   F totally real,   G^s absolutely simple adjoint,
```

and records that unramifiedness of `G` over `ℚ_p` forces `F` to be unramified at
`p` (see `MOONEN_CLAIM_595_GOOD_HODGE_COVER_SOURCE_AUDIT.md` §6.5.1).

Until now the corresponding Lean signature carried

```lean
F : Type u
IsTotallyReal : Type u → Prop
IsUnramifiedNumberFieldAt : Type u → ℕ → Prop
```

i.e. an arbitrary type together with two caller-chosen predicates on arbitrary
types — classified `DETACHED_SEMANTIC_PREDICATE` in
`GLOBAL_SOURCE_TYPE_CENSUS.md` §4, because nothing in the arguments could make
those predicates mean total reality or unramifiedness.  The objects defined here
replace them by actual Mathlib notions.

**Scope.**  Only the field side is repaired.  The Weil restriction of the
algebraic group, and absolute simplicity of the adjoint group over `F`, remain
external: they need an algebraic-group carrier, which is the subject of
`Q_ALGEBRAIC_GROUP_CARRIER_FEASIBILITY.md`.
-/

namespace VasiuICM

universe u

/-- **`F` is unramified at the rational prime `p`** (Vasiu §6.5.1), expressed as
`p ∤ d_F` for the absolute discriminant `d_F = NumberField.discr F`.

This is an actual mathematical statement about the number field `F` and the
prime `p`: it has no caller-chosen component.  By Dedekind's ramification
theorem it implies that every prime `P` of `𝓞_F` above `p` is unramified.  The
implication needed here is proved below from Mathlib's different-ideal
criterion: the absolute discriminant lies in the different, so a prime above
`(p)` dividing the different would force `p ∣ d_F`. -/
def IsUnramifiedNumberFieldAt (F : Type*) [Field F] [NumberField F] (p : ℕ) : Prop :=
  ¬ ((p : ℤ) ∣ NumberField.discr F)

/-- **Discriminant-unramified implies local unramifiedness.**  If `p` does not
divide the absolute discriminant of a number field `F`, every prime of its
ring of integers above `(p)` is unramified in Mathlib's local algebraic sense.

This is the arithmetic direction used in Va3 Lemma 6.2.3.  The proof is the
different-ideal argument: `discr F` belongs to `differentIdeal ℤ (𝓞 F)`;
therefore a prime above `(p)` which divided the different would contain
`discr F`, contradicting `p ∤ discr F`. -/
theorem ringOfIntegers_isUnramifiedAt_of_discr_not_dvd
    {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (h : IsUnramifiedNumberFieldAt F p)
    (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime]
    (hP : P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) :
    Algebra.IsUnramifiedAt ℤ P := by
  rw [← not_dvd_differentIdeal_iff]
  intro hdiv
  have hmem :
      ((NumberField.discr F : ℤ) : NumberField.RingOfIntegers F) ∈ P :=
    (Ideal.dvd_iff_le.mp hdiv)
      (NumberField.discr_mem_differentIdeal F (NumberField.RingOfIntegers F))
  have hmem' : NumberField.discr F ∈ P.under ℤ := hmem
  rw [← hP.over] at hmem'
  exact h (Ideal.mem_span_singleton.mp hmem')

/-- **Vasiu's ramification-index formulation.**  At every prime `P` above the
rational prime `p`, discriminant-unramifiedness forces `e(P | p) = 1`. -/
theorem ringOfIntegers_ramificationIdx_eq_one_of_discr_not_dvd
    {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) (h : IsUnramifiedNumberFieldAt F p)
    (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime]
    (hP : P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) :
    Ideal.ramificationIdx'
        (Ideal.span ({(p : ℤ)} : Set ℤ)) P = 1 := by
  letI : Algebra.IsUnramifiedAt ℤ P :=
    ringOfIntegers_isUnramifiedAt_of_discr_not_dvd h P hP
  have hspan : Ideal.span ({(p : ℤ)} : Set ℤ) ≠ ⊥ := by
    intro heq
    have hmem : (p : ℤ) ∈ (⊥ : Ideal ℤ) := by
      rw [← heq]
      exact Ideal.mem_span_singleton_self _
    simp [hp.ne_zero] at hmem
  have hPbot : P ≠ ⊥ := by
    intro heq
    apply hspan
    rw [hP.over, heq]
    simp
  -- Mathlib v4.34: the classical ramification index is now `Ideal.ramificationIdx'`;
  -- it agrees with the new `P.ramificationIdx ℤ` for nonzero `p` in a Dedekind domain.
  have hmap : (Ideal.span ({(p : ℤ)} : Set ℤ)).map
      (algebraMap ℤ (NumberField.RingOfIntegers F)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hspan
  rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ P hmap]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

/-- **The maximal discriminant-complement étale locus.**  After inverting the
absolute discriminant, the ring of integers of a number field is étale over
`ℤ`.  This is the global form of the different-ideal argument: every prime in
the basic open defined by the discriminant avoids the different, hence is
unramified, while the ring of integers is flat over `ℤ` and finite
presentation supplies the étale conclusion. -/
theorem ringOfIntegers_localizationAwayDiscriminant_etale
    (F : Type*) [Field F] [NumberField F] :
    Algebra.Etale ℤ
      (Localization.Away
        ((NumberField.discr F : ℤ) : NumberField.RingOfIntegers F)) := by
  letI : Algebra.FinitePresentation ℤ (NumberField.RingOfIntegers F) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale]
  intro P hP
  have hunram : Algebra.IsUnramifiedAt ℤ P.asIdeal := by
    rw [← not_dvd_differentIdeal_iff]
    intro hdiv
    have hmem :
        ((NumberField.discr F : ℤ) : NumberField.RingOfIntegers F) ∈ P.asIdeal :=
      (Ideal.dvd_iff_le.mp hdiv)
        (NumberField.discr_mem_differentIdeal F (NumberField.RingOfIntegers F))
    exact hP hmem
  letI : Algebra.IsUnramifiedAt ℤ P.asIdeal := hunram
  exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat P.asIdeal

set_option synthInstance.maxHeartbeats 20000 in
/-- Localizing both `ℤ` and the ring of integers at the discriminant gives a
finite étale algebra.  The target localization uses the image of the source
multiplicative set, so module finiteness is the actual localization of the
finite `ℤ`-module `𝓞_F`. -/
theorem ringOfIntegers_localizationAwayDiscriminant_finite_etale
    (F : Type*) [Field F] [NumberField F] :
    let d : ℤ := NumberField.discr F
    let A := Localization.Away d
    let B := Localization
      (Algebra.algebraMapSubmonoid (NumberField.RingOfIntegers F)
        (Submonoid.powers d))
    letI : Algebra A B := localizationAlgebra (Submonoid.powers d)
      (NumberField.RingOfIntegers F)
    Algebra.Etale A B ∧ Module.Finite A B := by
  dsimp
  let d : ℤ := NumberField.discr F
  let O := NumberField.RingOfIntegers F
  let A := Localization.Away d
  let B := Localization (Algebra.algebraMapSubmonoid O (Submonoid.powers d))
  letI : Algebra A B := localizationAlgebra (Submonoid.powers d) O
  letI : Module.Finite A B :=
    Module.Finite.of_isLocalization ℤ O (Submonoid.powers d)
  letI : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hM : Algebra.algebraMapSubmonoid O (Submonoid.powers d) =
      Submonoid.powers (algebraMap ℤ O d) := by
    simp [Algebra.algebraMapSubmonoid]
  letI : IsLocalization (Submonoid.powers (algebraMap ℤ O d)) B := hM ▸ inferInstance
  -- Mathlib Dec 2026: `B` is literally `Localization.Away (algebraMap ℤ O d)` after `hM`, so
  -- transport the étale instance along that equality (an algebra equivalence restricted to `ℤ`
  -- now carries a different `ℤ`-action than the synthesized one).
  letI : Algebra.FormallyEtale ℤ B := by
    have h : Algebra.Etale ℤ (Localization (Submonoid.powers (algebraMap ℤ O d))) :=
      ringOfIntegers_localizationAwayDiscriminant_etale F
    have h2 : Algebra.Etale ℤ B := by
      change Algebra.Etale ℤ (Localization (Algebra.algebraMapSubmonoid O (Submonoid.powers d)))
      rw [hM]; exact h
    exact h2.formallyEtale
  exact
    ⟨⟨Algebra.FormallyEtale.localization_base (Submonoid.powers d), inferInstance⟩,
      inferInstance⟩

/-- If `p ∤ discr(F)`, the canonical inclusion `ℤ → ℤ_(p)` factors through
`ℤ[1/discr(F)]`.  This is the exact base map used to specialize the global
discriminant-complement étale locus at `p`. -/
noncomputable def discriminantAwayToIntLocalizedAt
    {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (h : IsUnramifiedNumberFieldAt F p) :
    Localization.Away (NumberField.discr F) →+* IntLocalizedAt p hp := by
  apply Localization.awayLift (algebraMap ℤ (IntLocalizedAt p hp))
  exact IsLocalization.map_units (IntLocalizedAt p hp)
    ⟨NumberField.discr F, (mem_intPrimeCompl_iff hp _).2 h⟩

set_option synthInstance.maxHeartbeats 20000 in
/-- **Finite étaleness over the actual Target-M local base.**  If the rational
prime `p` does not divide the discriminant of `F`, base-changing the finite
étale discriminant-complement integral closure along
`ℤ[1/discr(F)] → ℤ_(p)` produces a finite étale `ℤ_(p)`-algebra.  This is the
semilocal arithmetic extension used before choosing any single prime above
`p`; no false finiteness assertion about `𝓞_{F,P}` is made. -/
theorem ringOfIntegers_finite_etale_over_intLocalizedAt_of_discr_not_dvd
    {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (h : IsUnramifiedNumberFieldAt F p) :
    let d : ℤ := NumberField.discr F
    let A := Localization.Away d
    let B := Localization
      (Algebra.algebraMapSubmonoid (NumberField.RingOfIntegers F)
        (Submonoid.powers d))
    letI : Algebra A B := localizationAlgebra (Submonoid.powers d)
      (NumberField.RingOfIntegers F)
    letI : Algebra A (IntLocalizedAt p hp) :=
      (discriminantAwayToIntLocalizedAt hp h).toAlgebra
    Algebra.Etale (IntLocalizedAt p hp)
        (TensorProduct A (IntLocalizedAt p hp) B) ∧
      Module.Finite (IntLocalizedAt p hp)
        (TensorProduct A (IntLocalizedAt p hp) B) := by
  dsimp
  let d : ℤ := NumberField.discr F
  let A := Localization.Away d
  let B := Localization
    (Algebra.algebraMapSubmonoid (NumberField.RingOfIntegers F)
      (Submonoid.powers d))
  letI : Algebra A B := localizationAlgebra (Submonoid.powers d)
    (NumberField.RingOfIntegers F)
  let hfiniteEtale := ringOfIntegers_localizationAwayDiscriminant_finite_etale F
  letI : Algebra.Etale A B := hfiniteEtale.1
  letI : Module.Finite A B := hfiniteEtale.2
  letI : Algebra A (IntLocalizedAt p hp) :=
    (discriminantAwayToIntLocalizedAt hp h).toAlgebra
  exact ⟨inferInstance, inferInstance⟩

/-- Unramifiedness at `p` only depends on the `ℚ`-isomorphism class of the
number field. -/
theorem isUnramifiedNumberFieldAt_of_algEquiv {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃ₐ[ℚ] L) {p : ℕ}
    (h : IsUnramifiedNumberFieldAt F p) : IsUnramifiedNumberFieldAt L p := by
  rwa [IsUnramifiedNumberFieldAt, ← NumberField.discr_eq_discr_of_algEquiv F e]

/-- **`ℚ` is unramified at every prime.**  Positive witness: the notion is
satisfiable.  (`NumberField.discr ℚ = 1`.) -/
theorem rat_isUnramifiedNumberFieldAt {p : ℕ} (hp : p.Prime) :
    IsUnramifiedNumberFieldAt ℚ p := by
  simp only [IsUnramifiedNumberFieldAt, Rat.numberField_discr]
  intro h
  have h1 : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one h)
  have := hp.two_le
  rcases h1 with h1 | h1 <;> omega

/-- **Negative witness: the notion is not vacuous.**  Every number field of
degree `> 1` over `ℚ` is ramified at some prime.  (Minkowski's bound, via
`NumberField.abs_discr_gt_two`: a nontrivial number field has `|d_F| > 2`, hence
`d_F` has a prime factor.)  In particular `IsUnramifiedNumberFieldAt` is a
genuine restriction on `(F, p)`, not a predicate satisfied by everything. -/
theorem exists_ramified_prime_of_one_lt_finrank {F : Type*} [Field F] [NumberField F]
    (h : 1 < Module.finrank ℚ F) :
    ∃ p : ℕ, p.Prime ∧ ¬ IsUnramifiedNumberFieldAt F p := by
  have h2 : 2 < |NumberField.discr F| := NumberField.abs_discr_gt_two h
  have hne : (NumberField.discr F).natAbs ≠ 1 := by
    intro hh
    rw [Int.abs_eq_natAbs, hh] at h2
    norm_num at h2
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  refine ⟨p, hp, ?_⟩
  simp only [IsUnramifiedNumberFieldAt, not_not]
  exact (Int.natCast_dvd_natCast.mpr hdvd).trans (Int.natAbs_dvd.mpr dvd_rfl)

/-- **The field `F` of Vasiu §6.5.1**: a totally real number field which is
unramified at the prime `p`.

Every condition is an actual Mathlib notion — `Field`, `NumberField`,
`NumberField.IsTotallyReal`, and `IsUnramifiedNumberFieldAt` — so the caller
chooses the field, but not the *meaning* of "totally real number field
unramified at `p`". -/
structure TotallyRealUnramifiedField (p : ℕ) where
  /-- The underlying set of the field. -/
  carrier : Type u
  /-- `F` is a field. -/
  [field : Field carrier]
  /-- `F` is a number field: a finite extension of `ℚ`. -/
  [numberField : NumberField carrier]
  /-- **Vasiu §6.5.1**: `F` is totally real, i.e. every infinite place is real. -/
  [totallyReal : NumberField.IsTotallyReal carrier]
  /-- **Vasiu §6.5.1**: `F` is unramified at `p`. -/
  unramifiedAtP : IsUnramifiedNumberFieldAt carrier p

attribute [instance] TotallyRealUnramifiedField.field
  TotallyRealUnramifiedField.numberField TotallyRealUnramifiedField.totallyReal

namespace TotallyRealUnramifiedField

/-- `ℚ` is a totally real number field unramified at every prime: a compiled
positive witness that the retyped source datum is inhabited. -/
def rat {p : ℕ} (hp : p.Prime) : TotallyRealUnramifiedField.{0} p where
  carrier := ℚ
  unramifiedAtP := rat_isUnramifiedNumberFieldAt hp

@[simp] theorem rat_carrier {p : ℕ} (hp : p.Prime) : (rat hp).carrier = ℚ := rfl

/-- The degree `[F : ℚ]` of the source field is finite and positive. -/
theorem finrank_pos {p : ℕ} (F : TotallyRealUnramifiedField.{u} p) :
    0 < Module.finrank ℚ F.carrier :=
  Module.finrank_pos

end TotallyRealUnramifiedField

end VasiuICM

#print axioms VasiuICM.ringOfIntegers_finite_etale_over_intLocalizedAt_of_discr_not_dvd
#print axioms VasiuICM.exists_ramified_prime_of_one_lt_finrank
#print axioms VasiuICM.TotallyRealUnramifiedField.rat
