import RequestProject.Reuse.NormalFractionDVRDenominatorSeparator
import Mathlib.RingTheory.Localization.AsSubring

/-! Actual normal-domain fraction separation by a produced DVR localization,
and the verticality of any obstruction after inverting one element. -/
noncomputable section
namespace VasiuICM.NormalFractionSeparator
variable (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

theorem fraction_not_mem_localization_of_denominator
    (q : Ideal A) [q.IsPrime] (a b : A) (ha : a ≠ 0)
    (hbad : algebraMap A (Localization.AtPrime q) b ∉
      Ideal.span {algebraMap A (Localization.AtPrime q) a}) :
    algebraMap A K b / algebraMap A K a ∉
      Localization.subalgebra.ofField K q.primeCompl q.primeCompl_le_nonZeroDivisors := by
  rintro ⟨n, s, hs, hx⟩
  have haK : algebraMap A K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha
  have hsK : algebraMap A K s ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr (fun h => hs (h ▸ q.zero_mem))
  have hcross : algebraMap A K b * algebraMap A K s =
      algebraMap A K n * algebraMap A K a :=
    (div_eq_div_iff haK hsK).mp (by simpa only [div_eq_mul_inv] using! hx)
  have hsb : s * b ∈ Ideal.span {a} := by
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨n, ?_⟩
    apply IsFractionRing.injective A K
    simpa only [map_mul, mul_comm] using! hcross.symm
  have hlocal := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime q)) hsb
  rw [Ideal.map_span, Set.image_singleton, map_mul] at hlocal
  exact hbad ((Ideal.unit_mul_mem_iff_mem _
    (IsLocalization.map_units (Localization.AtPrime q) ⟨s, hs⟩)).mp hlocal)

theorem exists_dvr_fraction_separator (x : K)
    (hx : x ∉ Set.range (algebraMap A K)) :
    ∃ q : Ideal A, ∃ hq : q.IsPrime,
      @IsDiscreteValuationRing (Localization.AtPrime q) _
        (IsLocalization.isDomain_of_local_atPrime hq) ∧
      x ∉ Localization.subalgebra.ofField K q.primeCompl
        (@Ideal.primeCompl_le_nonZeroDivisors A _ _ q hq) := by
  obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have haK : algebraMap A K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha0
  have hb : b ∉ Ideal.span {a} := by
    intro hb
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hb
    apply hx
    refine ⟨k, ?_⟩
    rw [← hk, map_mul, mul_div_cancel_right₀ _ haK]
  obtain ⟨q, hq, hdvr, hbad⟩ := exists_dvr_denominator_separator A a b ha0 hb
  letI : q.IsPrime := hq
  exact ⟨q, hq, hdvr, fraction_not_mem_localization_of_denominator A K q a b ha0 hbad⟩

/-- If a power of t clears a fraction, any prime localization excluding that
fraction must contain t. This produces verticality, not an assumption of it. -/
theorem obstruction_prime_contains_clearing_element
    (q : Ideal A) [q.IsPrime] (x : K) (t : A)
    (hbad : x ∉ Localization.subalgebra.ofField K q.primeCompl q.primeCompl_le_nonZeroDivisors)
    (hclear : ∃ n : ℕ, ∃ c : A, algebraMap A K c = algebraMap A K t ^ n * x) :
    t ∈ q := by
  by_contra ht
  obtain ⟨n, c, hc⟩ := hclear
  have hpow : t ^ n ∈ q.primeCompl := q.primeCompl.pow_mem ht n
  have hne : algebraMap A K (t ^ n) ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr (fun h => hpow (h ▸ q.zero_mem))
  apply hbad
  refine ⟨c, t ^ n, hpow, ?_⟩
  apply (eq_mul_inv_iff_mul_eq₀ hne).mpr
  simpa only [map_pow, mul_comm] using! hc.symm

end VasiuICM.NormalFractionSeparator
#print axioms VasiuICM.NormalFractionSeparator.fraction_not_mem_localization_of_denominator
#print axioms VasiuICM.NormalFractionSeparator.exists_dvr_fraction_separator
#print axioms VasiuICM.NormalFractionSeparator.obstruction_prime_contains_clearing_element
