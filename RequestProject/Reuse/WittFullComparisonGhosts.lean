import RequestProject.Reuse.WittFullComparisonMultiplier
import RequestProject.Reuse.WittFrobeniusDecomposition

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittFinTwoFrobenius_X (i : Fin 2) : σ (MvPowerSeries.X i) = (MvPowerSeries.X i)^p := by
  rw [wittPowerSeriesFrobenius_as_expand, MvPowerSeries.map_X, MvPowerSeries.expand_X]

theorem wittFinTwoFrobenius_iterate_E (n : ℕ) :
    σ^[n] E = (p : S) - (MvPowerSeries.X (0 : Fin 2))^(p^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, map_natCast, map_pow,
      wittFinTwoFrobenius_X, ← pow_mul, pow_succ']

theorem wittFinTwoFullWittKappa_ghost (a : S) (n : ℕ) :
    WittVector.ghostComponent n (wittFinTwoFullWittKappa p k a) =
      Ideal.Quotient.mk (Ideal.span {E}) (σ^[n] a) := by
  rw [← wittFinTwoCanonicalDelta_ghost p k a n]
  change WittVector.ghostComponent n (WittVector.map (Ideal.Quotient.mk (Ideal.span {E}))
    (wittFinTwoCanonicalDelta p k a)) = _
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial,
    map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff]

theorem wittFinTwoQuotient_X_zero :
    Ideal.Quotient.mk (Ideal.span {E}) (MvPowerSeries.X (0 : Fin 2)) = (p : Q) := by
  have h : Ideal.Quotient.mk (Ideal.span {E}) E = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton E))
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact h.symm

theorem wittFullComparisonMultiplier_prime_ghost (n : ℕ) :
    (p : Q) * WittVector.ghostComponent n (wittFullComparisonMultiplier p k) =
      (p : Q) - (p : Q)^(p^(n+1)) := by
  have h := congrArg (WittVector.ghostComponent (p := p) (R := Q) (n+1))
    (wittFullComparisonMultiplier_verschiebung p k)
  rw [WittVector.ghostComponent_verschiebung, wittFinTwoFullWittKappa_ghost,
    wittFinTwoFrobenius_iterate_E, map_sub, map_natCast, map_pow, wittFinTwoQuotient_X_zero] at h
  exact h

end VasiuICM
