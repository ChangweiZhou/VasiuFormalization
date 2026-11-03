import RequestProject.Reuse.WittFiniteTargetStepResidue
import RequestProject.Reuse.WittRestrictedJacobson

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n)

def wittFiniteTargetResidueHom : wittFiniteTargetRestrictedSubring p k n hn →+* k :=
  (wittFiniteTargetResidue p k n hn).comp (wittFiniteTargetConstantCoeff p k n hn)

theorem wittFiniteTargetResidueHom_full (w : wittFinTwoRestrictedSubring p k) :
    wittFiniteTargetResidueHom p k n hn (wittFullToFiniteRestrictedMap p k n hn w) =
      wittRestrictedResidue p k w := by
  change wittFiniteTargetResidue p k n hn
    (wittFiniteTargetConstantCoeff p k n hn (wittFullToFiniteRestrictedMap p k n hn w)) = _
  rw [wittFullToFiniteRestrictedMap_constantCoeff,wittFiniteTargetResidue_mk]
  rfl

theorem wittFiniteTargetResidueHom_step
    (w : wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) :
    wittFiniteTargetResidueHom p k n hn (wittFiniteTargetStepMap p k n hn w) =
      wittFiniteTargetResidueHom p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) w := by
  change wittFiniteTargetResidue p k n hn
    (wittFiniteTargetConstantCoeff p k n hn (wittFiniteTargetStepMap p k n hn w)) = _
  rw [wittFiniteTargetStepMap_constantCoeff,wittFiniteTargetStep_residue]
  rfl
end VasiuICM
