import RequestProject.Reuse.WittIdealPowerSectionSplit
import RequestProject.Reuse.WittSectionRestrictedSubring
import RequestProject.Reuse.WittLinearQuotientLocalIdeal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteTargetSubringLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

theorem wittFiniteTarget_residue_kernel_base : RingHom.ker (wittLinearQuotientResidue p k) = m := by
  rw [wittLinearQuotientResidue_kernel,wittLinearQuotient_maximalIdeal]

def wittFiniteTargetResidue (n : ℕ) (hn : 1≤n) : (Q ⧸ m^n) →+* k :=
  idealPowerResidueMap Q k m (wittLinearQuotientResidue p k)
    (wittFiniteTarget_residue_kernel_base p k) n hn

theorem wittFiniteTargetResidue_mk (n : ℕ) (hn : 1≤n) (x : Q) :
    wittFiniteTargetResidue p k n hn (Ideal.Quotient.mk (m^n) x) =
      wittLinearQuotientResidue p k x := rfl

theorem wittFiniteTargetResidue_kernel (n : ℕ) (hn : 1≤n) :
    RingHom.ker (wittFiniteTargetResidue p k n hn) = Ideal.map (Ideal.Quotient.mk (m^n) : Q →+* (Q ⧸ m^n)) m :=
  idealPowerResidueMap_kernel Q k m (wittLinearQuotientResidue p k)
    (wittFiniteTarget_residue_kernel_base p k) n hn

def wittFiniteTargetSection (n : ℕ) : WittVector p k →+* WittVector p (Q ⧸ m^n) :=
  wittIdealPowerSection p Q k m (wittFullCoefficientSection p k) n

theorem wittFiniteTargetSection_splitting (n : ℕ) (hn : 1≤n) :
    (WittVector.map (wittFiniteTargetResidue p k n hn)).comp
      (wittFiniteTargetSection p k n) = RingHom.id (WittVector p k) :=
  wittIdealPowerSection_splitting p Q k m (wittLinearQuotientResidue p k)
    (wittFiniteTarget_residue_kernel_base p k) (wittFullCoefficientSection p k)
    (wittFullCoefficientSection_splitting p k) n hn

def wittFiniteTargetRestrictedSubring (n : ℕ) (hn : 1≤n) : Subring (WittVector p (Q ⧸ m^n)) :=
  wittSectionRestrictedSubring p (Q ⧸ m^n) k (wittFiniteTargetResidue p k n hn)
    (wittFiniteTargetSection p k n)

theorem wittFiniteTargetRestrictedSubring_mem (n : ℕ) (hn : 1≤n) (w : WittVector p (Q ⧸ m^n)) :
    w ∈ wittFiniteTargetRestrictedSubring p k n hn ↔
      ∃ a : WittVector p k, w-wittFiniteTargetSection p k n a ∈
        wittRestrictedIdeal p (Q ⧸ m^n) (Ideal.map (Ideal.Quotient.mk (m^n) : Q →+* (Q ⧸ m^n)) m) := by
  change (∃ a : WittVector p k, wittIdealRestricted p (Q ⧸ m^n)
    (RingHom.ker (wittFiniteTargetResidue p k n hn)) (w-wittFiniteTargetSection p k n a)) ↔ _
  rw [wittFiniteTargetResidue_kernel]
  rfl
end VasiuICM
