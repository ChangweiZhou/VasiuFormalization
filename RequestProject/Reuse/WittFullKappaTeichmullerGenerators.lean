import RequestProject.Reuse.WittFrobeniusLiftTeichmuller
import RequestProject.Reuse.WittFullComparisonGhosts

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittFinTwoCanonicalDelta_X (i : Fin 2) :
    wittFinTwoCanonicalDelta p k (MvPowerSeries.X i) =
      WittVector.teichmuller p (MvPowerSeries.X i : S) :=
  wittFrobeniusLiftHom_teichmuller p S σ (wittFinTwo_prime_regular p k)
    (wittFinTwo_frobenius_dvd p k) _ (wittFinTwoFrobenius_X p k i)

theorem wittFinTwoFullWittKappa_X (i : Fin 2) :
    wittFinTwoFullWittKappa p k (MvPowerSeries.X i) =
      WittVector.teichmuller p (π (MvPowerSeries.X i)) := by
  change WittVector.map π (wittFinTwoCanonicalDelta p k (MvPowerSeries.X i)) = _
  rw [wittFinTwoCanonicalDelta_X, WittVector.map_teichmuller]

theorem wittFinTwoFullWittKappa_X_zero :
    wittFinTwoFullWittKappa p k (MvPowerSeries.X (0 : Fin 2)) =
      WittVector.teichmuller p (p : Q) := by
  rw [wittFinTwoFullWittKappa_X, wittFinTwoQuotient_X_zero]

theorem wittFinTwoFullWittKappa_monomial (a b : ℕ) :
    wittFinTwoFullWittKappa p k ((MvPowerSeries.X (0 : Fin 2))^a * (MvPowerSeries.X (1 : Fin 2))^b) =
      WittVector.teichmuller p ((p : Q)^a * (π (MvPowerSeries.X (1 : Fin 2)))^b) := by
  rw [map_mul, map_pow, map_pow, wittFinTwoFullWittKappa_X_zero,
    wittFinTwoFullWittKappa_X, map_mul, map_pow, map_pow]

end VasiuICM
