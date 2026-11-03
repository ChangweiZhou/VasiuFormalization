import RequestProject.Reuse.WittFullComparisonGhosts
import RequestProject.Reuse.WittLinearQuotientPrimeRegular
import RequestProject.Reuse.WittUnitOfGhostUnits

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittFullComparisonMultiplier_ghost (n : ℕ) :
    WittVector.ghostComponent n (wittFullComparisonMultiplier p k) =
      1 - (p : Q)^(p^(n+1)-1) := by
  apply (wittLinearQuotient_prime_regular p k).left
  dsimp only
  rw [wittFullComparisonMultiplier_prime_ghost, mul_sub, mul_one]
  congr 1
  have hp : 0 < p^(n+1) := pow_pos (Fact.out : p.Prime).pos _
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_of_lt hp)]

theorem wittFullComparisonMultiplier_isUnit : IsUnit (wittFullComparisonMultiplier p k) := by
  apply wittUnit_of_ghost_units p Q (wittLinearQuotient_prime_regular p k)
  intro n
  rw [wittFullComparisonMultiplier_ghost]
  apply wittLinearQuotient_one_sub_prime_pow_unit
  have hp : 1 < p^(n+1) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)
  omega

end VasiuICM
