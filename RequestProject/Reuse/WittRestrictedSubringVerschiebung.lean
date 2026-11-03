import RequestProject.Reuse.WittSectionVerschiebungDefect
import RequestProject.Reuse.WittRestrictedSubringFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittFinTwoRestrictedSubring_verschiebung_mem (hp : 3 ≤ p) (w : WittVector p Q)
    (hw : w ∈ wittFinTwoRestrictedSubring p k) :
    WittVector.verschiebung w ∈ wittFinTwoRestrictedSubring p k := by
  exact wittSectionRestrictedSubring_verschiebung_mem p Q k hp
    (wittLinearQuotientResidue p k) (wittFullCoefficientSection p k)
    (wittFullCoefficientSection_frobenius p k) w hw

def wittFinTwoRestrictedVerschiebung (hp : 3 ≤ p) :
    wittFinTwoRestrictedSubring p k →+ wittFinTwoRestrictedSubring p k where
  toFun w := ⟨WittVector.verschiebung (w : WittVector p Q),
    wittFinTwoRestrictedSubring_verschiebung_mem p k hp w w.property⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _

theorem wittFinTwoRestrictedVerschiebung_coe (hp : 3 ≤ p)
    (w : wittFinTwoRestrictedSubring p k) :
    (wittFinTwoRestrictedVerschiebung p k hp w : WittVector p Q) =
      WittVector.verschiebung (w : WittVector p Q) := rfl

theorem wittFinTwoRestricted_frobenius_verschiebung (hp : 3 ≤ p)
    (w : wittFinTwoRestrictedSubring p k) :
    wittFinTwoRestrictedFrobenius p k (wittFinTwoRestrictedVerschiebung p k hp w) = w * p := by
  apply Subtype.ext
  exact WittVector.frobenius_verschiebung (w : WittVector p Q)

end VasiuICM
