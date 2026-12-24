import Mathlib.RingTheory.DedekindDomain.AdicValuation

-- Mathlib v4.31: instance search on adic completions and adeles is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# Weak approximation in finite products of adic completions

Adapted from the ideal approximation and Chinese-remainder proofs in
Anthropic FLT aa2d8b34692b16c70f699536de0d8e75b9a3e9ef,
Definitions/Def_DedekindDomain_AdicValuation_InlineSpecific.lean and
Definitions/Def_DedekindDomain_Completion_BaseChange.lean.
See third_party/fermats-last-theorem for license and source provenance.

First approximate integral fractions and completed integers by ring elements.
Chinese remainder combines these at distinct primes. A common nonzero
denominator then gives simultaneous approximation of arbitrary completed
elements, hence density of the actual diagonal fraction-field map.
-/

noncomputable section
open IsDedekindDomain WithZero
open scoped Classical WithZero
namespace VasiuICM.CMIntegralApproximation
variable {A : Type*} [CommRing A] [IsDedekindDomain A] (v : HeightOneSpectrum A)

theorem intValuation_multiplicity {a : A} (ha : a ≠ 0) :
    v.intValuation a = exp (-(multiplicity v.asIdeal (Ideal.span {a}) : ℤ)) := by
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  rw [v.intValuation_if_neg ha, Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot]
  nth_rw 1 [← normalize_eq v.asIdeal]
  congr
  symm
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [← UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI]

theorem exists_nat_exp {x : ℤᵐ⁰} (hx : x ≠ 0) (hx' : x ≤ 1) :
    ∃ n : ℕ, exp (-(n : ℤ)) = x := by
  lift x to Multiplicative ℤ using hx
  norm_cast at hx'
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg_of_nonpos hx')
  use n
  rw [← hn, Int.neg_neg]
  rfl

theorem emultiplicity_of_valuation {a : A} {n : ℕ}
    (h : v.intValuation a = exp (-(n : ℤ))) :
    emultiplicity v.asIdeal (Ideal.span {a}) = n := by
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at h
    exact exp_ne_zero h.symm
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  simp only [v.intValuation_if_neg ha, exp_injective.eq_iff, neg_inj, Nat.cast_inj] at h
  rw [← h, UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI,
    Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot, normalize_eq]

theorem exists_mul_sub_small {a b : A} {gamma : ℤᵐ⁰} (hg : gamma ≠ 0)
    (hga : gamma ≤ v.intValuation a) (hba : v.intValuation b ≤ v.intValuation a) :
    ∃ y : A, v.intValuation (y * a - b) ≤ gamma := by
  obtain ⟨n, hn⟩ := exists_nat_exp hg (hga.trans (v.intValuation_le_one a))
  rw [← hn] at hga ⊢
  have ha : a ≠ 0 := by intro hz; simp [hz] at hga
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  rw [intValuation_multiplicity v ha, exp_le_exp, neg_le_neg_iff, Int.ofNat_le] at hga
  have hm : emultiplicity v.asIdeal (Ideal.span {a}) ≤ n :=
    (emultiplicity_of_valuation v (intValuation_multiplicity v ha)).le.trans
      (ENat.coe_le_coe.mpr hga)
  have hb : b ∈ v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a}) := by
    rwa [← v.intValuation_le_pow_iff_mem, ← intValuation_multiplicity v ha]
  rw [← Ideal.irreducible_pow_sup_of_ge v.irreducible n hm] at hb
  obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.mp hb
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hz
  refine ⟨y, ?_⟩
  rwa [hy, ← hxz, sub_add_cancel_right, v.intValuation_le_pow_iff_mem, neg_mem_iff]

variable (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]

theorem approximate_integral_fraction (x : F) (hx : v.valuation F x ≤ 1)
    (gamma : ℤᵐ⁰ˣ) :
    ∃ a : A, v.valuation F (algebraMap A F a - x) < gamma := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hvd : v.intValuation d ≠ 0 := v.intValuation_ne_zero d hd0
  have hdF : algebraMap A F d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    div_le_one₀ (WithZero.pos_iff_ne_zero.mpr hvd)] at hx
  obtain ⟨g, hg, hgg, hgd⟩ := WithZero.exists_ne_zero_and_lt_and_lt
    (mul_ne_zero hvd gamma.ne_zero) hvd
  obtain ⟨a, ha⟩ := exists_mul_sub_small v hg hgd.le hx
  refine ⟨a, ?_⟩
  rw [sub_div' hdF, ← map_mul, ← map_sub, map_div₀,
    v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    div_lt_iff₀ (WithZero.pos_iff_ne_zero.mpr hvd)]
  exact ha.trans_lt (by simpa [mul_comm] using! hgg)

/-- Mathlib Dec 2026: `Valued.mem_nhds` is stated with the restricted valuation, so a ball of
radius `gamma : ℤᵐ⁰ˣ` is shown to be a neighbourhood through a point of valuation `gamma`. -/
theorem adicBall_mem_nhds (w : HeightOneSpectrum A) (x : w.adicCompletion F) (gamma : ℤᵐ⁰ˣ) :
    {y : w.adicCompletion F | Valued.v (y - x) < gamma} ∈ nhds x := by
  obtain ⟨z, hz⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective (K := F) w (gamma : ℤᵐ⁰)
  have hz0 : (Valued.v : Valuation (w.adicCompletion F) ℤᵐ⁰).restrict z ≠ 0 :=
    ((Valuation.restrict_pos_iff _ z).mpr (by rw [hz]; exact zero_lt_iff.mpr gamma.ne_zero)).ne'
  rw [Valued.mem_nhds]
  refine ⟨Units.mk0 _ hz0, fun y hy => ?_⟩
  simpa [hz] using hy

theorem approximate_completion_integer (x : v.adicCompletion F)
    (hx : Valued.v x ≤ 1) (gamma : ℤᵐ⁰ˣ) :
    ∃ a : A, Valued.v (algebraMap A (v.adicCompletion F) a - x) < gamma := by
  have hball : {y : v.adicCompletion F | Valued.v (y - x) < gamma} ∈ nhds x :=
    adicBall_mem_nhds F v x gamma
  have hint : {y : v.adicCompletion F | Valued.v y ≤ 1} ∈ nhds x := by
    refine Filter.mem_of_superset
      ((Valued.isOpen_closedBall (v.adicCompletion F) one_ne_zero).mem_nhds ?_) fun y hy => ?_
    · simpa [Valuation.restrict_le_iff_le_embedding] using hx
    · simpa [Valuation.restrict_le_iff_le_embedding] using hy
  -- Mathlib Dec 2026: the adic completion is a structure around the uniform completion.
  have hdense : DenseRange (fun y : WithVal (v.valuation F) => (y : v.adicCompletion F)) :=
    (HeightOneSpectrum.adicCompletion.ofCompletion_surjective F v).denseRange.comp
      UniformSpace.Completion.denseRange_coe (HeightOneSpectrum.adicCompletion.continuous_ofCompletion F v)
  obtain ⟨y, hy, hyint⟩ := hdense.mem_nhds (Filter.inter_mem hball hint)
  have hy' : v.valuation F ((WithVal.equiv (v.valuation F)) y) ≤ 1 := by
    change Valued.v (y : v.adicCompletion F) ≤ 1 at hyint
    change Valued.v (HeightOneSpectrum.adicCompletion.ofCompletion (y : (v.valuation F).Completion)) ≤ 1 at hyint
    rwa [HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply, Valued.valuedCompletion_apply] at hyint
  obtain ⟨a, ha⟩ := approximate_integral_fraction v F _ hy' gamma
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap A (v.adicCompletion F) a -
      (y : v.adicCompletion F)) < gamma := by
    change Valued.v ((algebraMap A (WithVal (v.valuation F)) a : v.adicCompletion F) -
      (y : v.adicCompletion F)) < gamma
    change Valued.v ((HeightOneSpectrum.adicCompletion.equiv F v).symm
      ((algebraMap A (WithVal (v.valuation F)) a : (v.valuation F).Completion)) -
      (HeightOneSpectrum.adicCompletion.equiv F v).symm (y : (v.valuation F).Completion)) < gamma
    rw [← map_sub]
    change Valued.v (HeightOneSpectrum.adicCompletion.ofCompletion (_ : (v.valuation F).Completion)) < _
    rw [HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply, ← UniformSpace.Completion.coe_sub,
      Valued.valuedCompletion_apply]
    exact ha
  have hh := Valuation.map_add_lt Valued.v ha' hy
  simpa only [sub_add_sub_cancel] using! hh

theorem exists_nat_exp_lt (gamma : ℤᵐ⁰ˣ) :
    ∃ n : ℕ, exp (-(n : ℤ)) < (gamma : ℤᵐ⁰) := by
  refine ⟨(log (gamma : ℤᵐ⁰)).natAbs + 1, ?_⟩
  rw [← log_lt_log exp_ne_zero gamma.ne_zero, log_exp]
  have hh : -(log (gamma : ℤᵐ⁰)) ≤ ((-(log (gamma : ℤᵐ⁰))).natAbs : ℤ) := Int.le_natAbs
  simp only [Int.natAbs_neg, Nat.cast_add, Nat.cast_one] at *
  omega

theorem approximate_integer_family {ι : Type*} (s : Finset ι)
    (primes : ι → HeightOneSpectrum A) (hinj : Function.Injective primes)
    (x : (i : ι) → (primes i).adicCompletionIntegers F) (gamma : ι → ℤᵐ⁰ˣ) :
    ∃ a : A, ∀ i ∈ s,
      Valued.v (algebraMap A ((primes i).adicCompletion F) a - (x i).val) < gamma i := by
  choose f hf using fun i : s =>
    approximate_completion_integer (primes i) F (x i).val (x i).property (gamma i)
  choose n hn using fun i => exists_nat_exp_lt (gamma i)
  have hdistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (primes i).asIdeal ≠ (primes j).asIdeal := by
    intro i hi j hj hij he
    exact hij (hinj (HeightOneSpectrum.ext he))
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (fun i => (primes i).asIdeal) n (fun i _ => (primes i).prime) hdistinct f
  refine ⟨a, fun i hi => ?_⟩
  have hval := ((primes i).intValuation_le_pow_iff_mem _ _).mpr (ha i hi)
  have hsmall : Valued.v (algebraMap A ((primes i).adicCompletion F) (a - f ⟨i,hi⟩)) <
      gamma i := by
    change Valued.v ((algebraMap A (WithVal ((primes i).valuation F))
      (a - f ⟨i,hi⟩)) : (primes i).adicCompletion F) < gamma i
    rw [HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply, Valued.valuedCompletion_apply]
    change (primes i).valuation F (algebraMap A F (a - f ⟨i,hi⟩)) < gamma i
    rw [(primes i).valuation_of_algebraMap]
    exact hval.trans_lt (hn i)
  have hh := Valuation.map_add_lt Valued.v hsmall (hf ⟨i,hi⟩)
  simpa only [map_sub, sub_add_sub_cancel] using! hh

theorem common_denominator {ι : Type*} [Fintype ι]
    (primes : ι → HeightOneSpectrum A) (x : (i : ι) → (primes i).adicCompletion F) :
    ∃ b : A, b ≠ 0 ∧ ∀ i,
      x i * algebraMap A ((primes i).adicCompletion F) b ∈
        (primes i).adicCompletionIntegers F := by
  choose b hb hbint using fun i =>
    HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers (primes i) (x i)
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr (fun i _ => nonZeroDivisors.ne_zero (hb i)), ?_⟩
  intro i
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), map_mul, ← mul_assoc]
  exact ((primes i).adicCompletionIntegers F).mul_mem _ _ (hbint i)
    (HeightOneSpectrum.coe_algebraMap_mem A F (primes i) _)

theorem approximate_completion_family {ι : Type*} [Fintype ι]
    (primes : ι → HeightOneSpectrum A) (hinj : Function.Injective primes)
    (x : (i : ι) → (primes i).adicCompletion F) (gamma : ι → ℤᵐ⁰ˣ) :
    ∃ a : F, ∀ i,
      Valued.v (algebraMap F ((primes i).adicCompletion F) a - x i) < gamma i := by
  obtain ⟨b, hb, hbint⟩ := common_denominator F primes x
  let y : (i : ι) → (primes i).adicCompletionIntegers F := fun i => ⟨_, hbint i⟩
  have hbval (i : ι) : Valued.v (algebraMap A ((primes i).adicCompletion F) b) ≠ 0 := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation, (primes i).valuation_of_algebraMap]
    exact (primes i).intValuation_ne_zero b hb
  let delta : ι → ℤᵐ⁰ˣ := fun i => Units.mk0
    ((gamma i : ℤᵐ⁰) * Valued.v (algebraMap A ((primes i).adicCompletion F) b))
    (mul_ne_zero (gamma i).ne_zero (hbval i))
  obtain ⟨a, ha⟩ := approximate_integer_family F Finset.univ primes hinj y delta
  refine ⟨algebraMap A F a / algebraMap A F b, fun i => ?_⟩
  have hbi : algebraMap A ((primes i).adicCompletion F) b ≠ 0 :=
    (Valued.v : Valuation ((primes i).adicCompletion F) ℤᵐ⁰).ne_zero_iff.mp (hbval i)
  rw [map_div₀, ← IsScalarTower.algebraMap_apply A F ((primes i).adicCompletion F),
    ← IsScalarTower.algebraMap_apply A F ((primes i).adicCompletion F),
    div_sub' hbi, map_div₀, div_lt_iff₀ (WithZero.pos_iff_ne_zero.mpr (hbval i))]
  simpa only [y, delta, Units.val_mk0, mul_comm] using! ha i (Finset.mem_univ i)

theorem diagonal_dense {ι : Type*} [Fintype ι]
    (primes : ι → HeightOneSpectrum A) (hinj : Function.Injective primes) :
    DenseRange (algebraMap F ((i : ι) → (primes i).adicCompletion F)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨s, u, hu, hut⟩ := ht
  choose gamma hgamma using fun i => Valued.mem_nhds.mp (hu i)
  -- Mathlib Dec 2026: the radii live in the value group of the valuation; pass to `ℤᵐ⁰ˣ`.
  obtain ⟨a, ha⟩ := approximate_completion_family F primes hinj x
    (fun i => Units.map (MonoidWithZeroHom.ValueGroup₀.embedding :
      _ →*₀ ℤᵐ⁰).toMonoidHom (gamma i))
  refine ⟨algebraMap F _ a, hut ?_, ⟨a, rfl⟩⟩
  intro i hi
  apply hgamma i
  have h := ha i
  simp only [Set.mem_setOf_eq, Valuation.restrict_lt_iff_lt_embedding]
  exact h

end VasiuICM.CMIntegralApproximation

