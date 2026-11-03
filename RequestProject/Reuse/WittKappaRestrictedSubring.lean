import RequestProject.Reuse.WittSectionRestrictedSubring
import RequestProject.Reuse.WittKappaSectionRelativeLanding
import RequestProject.Reuse.WittLinearQuotientSectionUnique

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

def wittFinTwoRestrictedSubring : Subring (WittVector p Q) :=
  wittSectionRestrictedSubring p Q k (wittLinearQuotientResidue p k)
    (wittFullCoefficientSection p k)

def wittFinTwoRestrictedKappa : S →+* wittFinTwoRestrictedSubring p k :=
  (wittFinTwoFullWittKappa p k).codRestrict (wittFinTwoRestrictedSubring p k)
    (wittKappa_sectionRelative_mem p k)

theorem wittFinTwoRestrictedKappa_coe (a : S) :
    (wittFinTwoRestrictedKappa p k a : WittVector p Q) = wittFinTwoFullWittKappa p k a := rfl

theorem wittFinTwoRestrictedSubring_section_independent [Fintype k]
    (s : W →+* WittVector p Q)
    (hs : (WittVector.map (wittLinearQuotientResidue p k)).comp s = RingHom.id W) :
    wittSectionRestrictedSubring p Q k (wittLinearQuotientResidue p k) s =
      wittFinTwoRestrictedSubring p k := by
  rw [wittLinearQuotientSection_unique p k s hs]
  rfl

end VasiuICM
