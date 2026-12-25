import RequestProject.Vasiu.RationalPIntegralNormalizer
import RequestProject.Vasiu.RationalAwayPrimePowerResidue
import RequestProject.Vasiu.StandardModularFullLevelReduction

/-! # `p`-integrality of rational numbers at the place `p` of the finite adeles -/
noncomputable section
open IsDedekindDomain
namespace VasiuICM.RationalPIntegral

variable (p : ℕ) [hpf : Fact p.Prime]

theorem pInt_iff_not_dvd_den (x : ℚ) : PInt p x ↔ ¬ p ∣ x.den := by
  have hp := hpf.out
  constructor
  · rintro (rfl | h) hd
    · simp at hd; exact hp.one_lt.ne' hd
    by_cases hx : x = 0
    · subst hx; simp at hd; exact hp.one_lt.ne' hd
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h1 : p ∣ x.num.natAbs := Int.natCast_dvd.mp hn
      have hc : Nat.Coprime x.num.natAbs x.den := x.reduced
      have h2 : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h1 hd
      rw [hc] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnum] at h
    have hfin : FiniteMultiplicity p x.den :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.one_lt.ne', x.den_pos⟩
    have := multiplicity_pos_of_dvd hd hfin
    omega
  · intro hd
    by_cases hx : x = 0
    · left; exact hx
    right
    rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hd]
    simp only [Nat.cast_zero, sub_zero]
    exact Int.natCast_nonneg _

/-- The place of `ℚ` at `p`. -/
abbrev pPlace : HeightOneSpectrum ℤ := rationalPrimePlace ⟨p, hpf.out⟩

/-- A rational number is integral at the place `p` exactly when it is `p`-integral. -/
theorem algebraMap_mem_integers_iff (x : ℚ) :
    algebraMap ℚ ((pPlace p).adicCompletion ℚ) x ∈ (pPlace p).adicCompletionIntegers ℚ ↔
      PInt p x := by
  rw [pInt_iff_not_dvd_den, ← Rat.padicValuation_le_one_iff]
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self_apply]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have he := Rat.HeightOneSpectrum.valuation_equiv_padicValuation (pPlace p)
  have hq : Rat.HeightOneSpectrum.primesEquiv (pPlace p) = ⟨p, hpf.out⟩ :=
    Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _
  have := he.le_one_iff_le_one (x := x)
  rw [hq] at this
  exact this

theorem pPlace_asIdeal : (pPlace p).asIdeal = Ideal.span {(p : ℤ)} :=
  rationalPrimePlace_asIdeal ⟨p, hpf.out⟩

end VasiuICM.RationalPIntegral
#print axioms VasiuICM.RationalPIntegral.algebraMap_mem_integers_iff
