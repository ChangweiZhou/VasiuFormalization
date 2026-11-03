import RequestProject.Reuse.WittFiniteTargetRestrictedSubring
import RequestProject.Reuse.WittKappaRestrictedSubring
import RequestProject.Reuse.WittSectionRestrictedMapWitness

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance fullToFiniteRestrictedLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

theorem wittFullToFiniteRestricted_mem (n : ℕ) (hn : 1≤n) (w : WittVector p Q)
    (hw : w ∈ wittFinTwoRestrictedSubring p k) :
    WittVector.map (Ideal.Quotient.mk (m^n)) w ∈ wittFiniteTargetRestrictedSubring p k n hn := by
  have h := wittSectionRestricted_map_witness p Q (Q ⧸ m^n) k
    (Ideal.Quotient.mk (m^n)) m (wittLinearQuotientResidue p k)
    (wittFiniteTarget_residue_kernel_base p k) (wittFullCoefficientSection p k) w hw
  exact (wittFiniteTargetRestrictedSubring_mem p k n hn _).mpr h

def wittFullToFiniteRestrictedMap (n : ℕ) (hn : 1≤n) :
    wittFinTwoRestrictedSubring p k →+* wittFiniteTargetRestrictedSubring p k n hn :=
  ((WittVector.map (Ideal.Quotient.mk (m^n))).comp (wittFinTwoRestrictedSubring p k).subtype).codRestrict
    (wittFiniteTargetRestrictedSubring p k n hn)
    (fun w => wittFullToFiniteRestricted_mem p k n hn w w.property)

theorem wittFullToFiniteRestrictedMap_coe (n : ℕ) (hn : 1≤n)
    (w : wittFinTwoRestrictedSubring p k) :
    (wittFullToFiniteRestrictedMap p k n hn w : WittVector p (Q ⧸ m^n)) =
      WittVector.map (Ideal.Quotient.mk (m^n)) (w : WittVector p Q) := rfl
end VasiuICM
