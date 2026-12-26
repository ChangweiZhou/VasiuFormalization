import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.NumberField.Frobenius.Kummer.LocalUnit
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.FieldTheory.PowerDescent
import TauCeti.NumberTheory.Cyclotomic.PowerDescent

/-!
# Chevalley's congruence theorem for units (towards [De1, 1.15.2]), via Tau Ceti

Bridge file: the only place that imports Tau Ceti's Chebotarev density theorem, its Kummer local
unit criterion and its power-descent lemmas (Tau Ceti 8da081f, Apache 2.0).

Step 1 (`exists_not_pow_adicCompletion`): in a number field `L` containing a primitive `N`-th root
of unity, an element that is not an `N`-th power fails to be an `N`-th power in `L_w` for some
finite place `w` outside any given finite set, with `N ∉ w` and `a` a `w`-unit. Proof: a root `α`
of `X ^ N - a` in a splitting field `M` is moved by some `σ ∈ Gal(M/L)`; Chebotarev gives a place
outside the bad set whose Frobenius class is that of `σ`; at it the Kummer criterion
(`IsArithFrobAt.apply_eq_self_iff_exists_pow_eq_adicCompletion`) says `a` is not a local
`N`-th power.
-/

noncomputable section

open NumberField IsDedekindDomain Polynomial

namespace VasiuICM.Chevalley

variable {L : Type} [Field L] [NumberField L]

/-- **Kummer + Chebotarev.** -/
theorem exists_not_pow_adicCompletion {N : ℕ} (hN : 0 < N) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ N)
    {a : L} (ha : a ≠ 0) (hnot : ¬∃ y : L, y ^ N = a)
    {T : Set (HeightOneSpectrum (𝓞 L))} (hT : T.Finite) :
    ∃ w : HeightOneSpectrum (𝓞 L), w ∉ T ∧ (N : 𝓞 L) ∉ w.asIdeal ∧ w.valuation L a = 1 ∧
      ¬∃ b : w.adicCompletion L, b ^ N = algebraMap L (w.adicCompletion L) a := by
  classical
  set f : L[X] := X ^ N - C a with hf
  let M := f.SplittingField
  have hsep : f.Separable := separable_X_pow_sub_C a (by exact_mod_cast hN.ne') ha
  haveI : IsGalois L M := IsGalois.of_separable_splitting_field hsep
  haveI : NumberField M := NumberField.of_module_finite L M
  have hdeg : f.degree ≠ 0 := by
    rw [hf, degree_X_pow_sub_C hN]; exact_mod_cast hN.ne'
  have hdeg' : (f.map (algebraMap L M)).degree ≠ 0 := by rwa [degree_map]
  obtain ⟨α, hα⟩ := (SplittingField.splits f).exists_eval_eq_zero hdeg'
  have hαN : α ^ N = algebraMap L M a := by
    simpa [hf, sub_eq_zero] using hα
  have hαnot : α ∉ Set.range (algebraMap L M) := by
    rintro ⟨y, rfl⟩
    exact hnot ⟨y, (algebraMap L M).injective (by rw [map_pow, hαN])⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : M ≃ₐ[L] M, σ α ≠ α := by
    by_contra h
    push_neg at h
    exact hαnot ((InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (K := M) α).mpr h)
  set B : Set (HeightOneSpectrum (𝓞 L)) :=
    T ∪ {w | (N : 𝓞 L) ∈ w.asIdeal} ∪ {w | w.valuation L a ≠ 1} with hB
  have hBf : B.Finite := by
    refine (hT.union (TauCeti.finite_setOf_mem_asIdeal ?_)).union
      (HeightOneSpectrum.finite_setOfPred_valuation_ne_one ha)
    exact_mod_cast hN.ne'
  obtain ⟨w, hw, hwB⟩ :=
    (Chebotarev.infinite_frobeniusPrimeSet L M (ConjClasses.mk σ)).exists_notMem_finite hBf
  simp only [hB, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hwB
  obtain ⟨⟨hwT, hwN⟩, hwa⟩ := hwB
  refine ⟨w, hwT, hwN, hwa, ?_⟩
  obtain ⟨Q, hQ⟩ := Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw
  have : Q.val.IsPrime := Q.2.1
  have : Q.val.LiesOver w.asIdeal := Q.2.2
  intro hpow
  exact hσ ((IsArithFrobAt.apply_eq_self_iff_exists_pow_eq_adicCompletion hQ hζ hwN hwa
    hαN).mpr hpow)

end VasiuICM.Chevalley
