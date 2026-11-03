import RequestProject.Reuse.WittCoefficientCanonicalDelta
import RequestProject.Reuse.WittFrobeniusLiftNaturality
import RequestProject.Reuse.WittFrobeniusDecomposition

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W

theorem wittFinTwoFrobenius_C (a : W) :
    wittPowerSeriesFrobenius 2 p k (MvPowerSeries.C a) =
      MvPowerSeries.C (WittVector.frobenius a) := by
  rw [wittPowerSeriesFrobenius_as_expand, MvPowerSeries.map_C, MvPowerSeries.expand_C]

theorem wittCoefficientDelta_naturality (a : W) :
    WittVector.map (MvPowerSeries.C : W →+* S) (wittCoefficientCanonicalDelta p k a) =
      wittFinTwoCanonicalDelta p k (MvPowerSeries.C a) := by
  exact wittFrobeniusLiftHom_naturality p W S WittVector.frobenius
    (wittPowerSeriesFrobenius 2 p k) (wittCoefficient_prime_regular p k)
    (wittFinTwo_prime_regular p k) (wittCoefficient_frobenius_dvd p k)
    (wittFinTwo_frobenius_dvd p k) MvPowerSeries.C
    (fun b => (wittFinTwoFrobenius_C p k b).symm) a

end VasiuICM
