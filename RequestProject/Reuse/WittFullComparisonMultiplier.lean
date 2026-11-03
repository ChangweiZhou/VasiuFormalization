import RequestProject.Reuse.WittFrobeniusQuotientMap
import Mathlib.RingTheory.WittVector.Identities

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "σ" => wittPowerSeriesFrobenius 2 p k

def wittFullComparisonMultiplier : WittVector p Q :=
  WittVector.mk p (fun n => (wittFinTwoFullWittKappa p k E).coeff (n+1))

theorem wittFullComparisonMultiplier_coeff (n : ℕ) :
    (wittFullComparisonMultiplier p k).coeff n =
      (wittFinTwoFullWittKappa p k E).coeff (n+1) := rfl

theorem wittFullComparisonMultiplier_verschiebung :
    WittVector.verschiebung (wittFullComparisonMultiplier p k) = wittFinTwoFullWittKappa p k E := by
  apply WittVector.ext
  intro n
  cases n with
  | zero =>
    rw [WittVector.verschiebung_coeff_zero]
    exact (wittFinTwoFullWittKappa_ideal p k E (Ideal.subset_span (Set.mem_singleton E))).symm
  | succ n =>
    rw [WittVector.verschiebung_coeff_succ, wittFullComparisonMultiplier_coeff]

theorem wittFullComparisonMultiplier_prime_mul :
    (p : WittVector p Q) * wittFullComparisonMultiplier p k = wittFinTwoFullWittKappa p k (σ E) := by
  rw [mul_comm, ← WittVector.frobenius_verschiebung,
    wittFullComparisonMultiplier_verschiebung, wittFinTwoFullWittKappa_frobenius]

end VasiuICM
