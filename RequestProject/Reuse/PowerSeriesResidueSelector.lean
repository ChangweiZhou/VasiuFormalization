import RequestProject.Reuse.PowerSeriesResidueExponents

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [CommRing k]

theorem powerSeriesResidue_selector (r s : Fin d → Fin p)
    (n : Fin d →₀ ℕ) (f : MvPowerSeries (Fin d) k) :
    coeff (p • n + residueExponent d p s)
      (monomial (residueExponent d p r) 1 * expand p (Nat.ne_of_gt hp) f) =
        if r = s then coeff n f else 0 := by
  classical
  by_cases hrs : r = s
  · subst s
    rw [if_pos rfl, add_comm, coeff_add_monomial_mul, one_mul, coeff_expand_smul]
  · rw [if_neg hrs, coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]
      obtain ⟨i, hi⟩ : ∃ i, ¬ p ∣ (p • n + residueExponent d p s - residueExponent d p r) i := by
        by_contra! hall
        have hd : p • exponentQuotient d p
            (p • n + residueExponent d p s - residueExponent d p r) =
              p • n + residueExponent d p s - residueExponent d p r := by
          ext i
          simpa [exponentQuotient, Finsupp.smul_apply, smul_eq_mul] using! Nat.mul_div_cancel' (hall i)
        have he : p • exponentQuotient d p
            (p • n + residueExponent d p s - residueExponent d p r) + residueExponent d p r =
              p • n + residueExponent d p s := by
          rw [hd]
          ext i
          exact Nat.sub_add_cancel (hle i)
        have hr := congrArg (exponentResidue d p hp) he
        rw [exponentResidue_encode, exponentResidue_encode] at hr
        exact hrs hr
      exact coeff_expand_of_not_dvd p (Nat.ne_of_gt hp) f hi
    · rfl
end VasiuICM
#print axioms VasiuICM.powerSeriesResidue_selector
