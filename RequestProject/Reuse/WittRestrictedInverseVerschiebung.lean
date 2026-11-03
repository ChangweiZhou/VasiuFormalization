import RequestProject.Reuse.WittRestrictedVerschiebungReflection
import RequestProject.Reuse.WittRestrictedSubringVerschiebung
import RequestProject.Reuse.WittFullComparisonMultiplier

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittFinTwoRestrictedSubring_verschiebung_reflect (hp : 3 ≤ p)
    (w : WittVector p Q) (hw : WittVector.verschiebung w ∈ wittFinTwoRestrictedSubring p k) :
    w ∈ wittFinTwoRestrictedSubring p k :=
  wittSectionRestrictedSubring_verschiebung_reflect p Q k hp
    (wittLinearQuotientResidue p k) (wittFullCoefficientSection p k)
    (wittFullCoefficientSection_frobenius p k)
    (wittFullCoefficientSection_splitting p k) w hw

theorem wittFinTwoRestrictedSubring_shift_mem_of_coeff_zero (hp : 3 ≤ p)
    (w : WittVector p Q) (hw : w ∈ wittFinTwoRestrictedSubring p k) (h0 : w.coeff 0 = 0) :
    w.shift 1 ∈ wittFinTwoRestrictedSubring p k := by
  apply wittFinTwoRestrictedSubring_verschiebung_reflect p k hp
  have he := wittTeichmuller_shift_decomposition p Q w
  rw [h0, WittVector.teichmuller_zero, zero_add] at he
  rwa [he]

theorem wittFullComparisonMultiplier_restricted (hp : 3 ≤ p) :
    wittFullComparisonMultiplier p k ∈ wittFinTwoRestrictedSubring p k := by
  apply wittFinTwoRestrictedSubring_verschiebung_reflect p k hp
  rw [wittFullComparisonMultiplier_verschiebung]
  exact wittKappa_sectionRelative_mem p k E

end VasiuICM
