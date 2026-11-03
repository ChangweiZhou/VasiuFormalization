import RequestProject.Reuse.WittKappaRestrictedSubring
import RequestProject.Reuse.WittRestrictedShiftFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittFinTwoRestrictedSubring_frobenius_mem (w : WittVector p Q)
    (hw : w ∈ wittFinTwoRestrictedSubring p k) :
    WittVector.frobenius w ∈ wittFinTwoRestrictedSubring p k := by
  obtain ⟨a,ha⟩ := hw
  refine ⟨WittVector.frobenius a, ?_⟩
  have he : WittVector.frobenius w - wittFullCoefficientSection p k (WittVector.frobenius a) =
      WittVector.frobenius (w-wittFullCoefficientSection p k a) := by
    rw [map_sub, wittFullCoefficientSection_frobenius]
  rw [he]
  exact wittIdealRestricted_frobenius p Q (wittLinearQuotient_prime_regular p k)
    (RingHom.ker (wittLinearQuotientResidue p k)) _ ha

def wittFinTwoRestrictedFrobenius :
    wittFinTwoRestrictedSubring p k →+* wittFinTwoRestrictedSubring p k :=
  ((WittVector.frobenius (p := p) (R := Q)).comp (wittFinTwoRestrictedSubring p k).subtype).codRestrict
    (wittFinTwoRestrictedSubring p k) (fun w => wittFinTwoRestrictedSubring_frobenius_mem p k w w.property)

theorem wittFinTwoRestrictedFrobenius_coe (w : wittFinTwoRestrictedSubring p k) :
    (wittFinTwoRestrictedFrobenius p k w : WittVector p Q) = WittVector.frobenius (w : WittVector p Q) := rfl

theorem wittFinTwoRestrictedKappa_frobenius (a : S) :
    wittFinTwoRestrictedFrobenius p k (wittFinTwoRestrictedKappa p k a) =
      wittFinTwoRestrictedKappa p k (wittPowerSeriesFrobenius 2 p k a) := by
  apply Subtype.ext
  exact wittFinTwoFullWittKappa_frobenius p k a

end VasiuICM
