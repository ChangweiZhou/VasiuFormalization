import RequestProject.Reuse.WittRestrictedDividedFrobenius
import RequestProject.Reuse.WittRestrictedComparisonMultiplierUnit
import RequestProject.Reuse.WittFullKappaDividedCompatibility

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "B" => wittFinTwoRestrictedSubring p k
local notation "I" => RingHom.ker (wittRestrictedConstantCoeff p k)

def wittRestrictedKappaIdealElement (z : Ideal.span {E}) : I :=
  ⟨wittFinTwoRestrictedKappa p k z, by
    change WittVector.constantCoeff (wittFinTwoFullWittKappa p k z) = 0
    exact wittFinTwoFullWittKappa_ideal p k z z.property⟩

theorem wittRestrictedKappa_divided_compatibility (hp : 3 ≤ p) (z : Ideal.span {E}) :
    wittRestrictedDividedFrobenius p k hp (wittRestrictedKappaIdealElement p k z) =
      wittRestrictedComparisonMultiplier p k hp *
        wittFinTwoRestrictedKappa p k (wittFinTwoDividedFrobenius p k z) := by
  apply Subtype.ext
  exact wittFullKappa_divided_compatibility p k z

theorem wittRestrictedKappaIdealElement_coe (z : Ideal.span {E}) :
    ((wittRestrictedKappaIdealElement p k z : B) : WittVector p Q) =
      wittFinTwoFullWittKappa p k z := rfl

end VasiuICM
