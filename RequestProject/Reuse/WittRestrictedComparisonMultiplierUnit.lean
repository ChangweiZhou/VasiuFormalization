import RequestProject.Reuse.WittSectionRestrictedInverse
import RequestProject.Reuse.WittRestrictedInverseVerschiebung
import RequestProject.Reuse.WittFullComparisonMultiplierUnit

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

def wittRestrictedComparisonMultiplier (hp : 3 ≤ p) : wittFinTwoRestrictedSubring p k :=
  ⟨wittFullComparisonMultiplier p k, wittFullComparisonMultiplier_restricted p k hp⟩

theorem wittRestrictedComparisonMultiplier_coe (hp : 3 ≤ p) :
    (wittRestrictedComparisonMultiplier p k hp : WittVector p Q) = wittFullComparisonMultiplier p k := rfl

theorem wittRestrictedComparisonMultiplier_isUnit (hp : 3 ≤ p) :
    IsUnit (wittRestrictedComparisonMultiplier p k hp) :=
  wittSectionRestrictedSubring_isUnit p Q k (wittLinearQuotientResidue p k)
    (wittFullCoefficientSection p k) (wittFullCoefficientSection_splitting p k)
    (wittRestrictedComparisonMultiplier p k hp) (wittFullComparisonMultiplier_isUnit p k)

theorem wittRestrictedComparisonMultiplier_verschiebung (hp : 3 ≤ p) :
    wittFinTwoRestrictedVerschiebung p k hp (wittRestrictedComparisonMultiplier p k hp) =
      wittFinTwoRestrictedKappa p k E := by
  apply Subtype.ext
  exact wittFullComparisonMultiplier_verschiebung p k

end VasiuICM
