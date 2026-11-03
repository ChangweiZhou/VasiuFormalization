import RequestProject.Reuse.WittFiniteTargetResidueHom
import RequestProject.Reuse.SurjectiveResidueKernelJacobson

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local instance fullResidueJacobsonLocal : IsLocalRing (wittFinTwoRestrictedSubring p k) :=
  wittRestricted_isLocalRing p k
variable (n : ℕ) (hn : 1≤n)

theorem wittFiniteTargetResidueHom_kernel_le_jacobson :
    RingHom.ker (wittFiniteTargetResidueHom p k n hn) ≤
      Ring.jacobson (wittFiniteTargetRestrictedSubring p k n hn) := by
  have hfull : RingHom.ker (wittRestrictedResidue p k) ≤
      Ring.jacobson (wittFinTwoRestrictedSubring p k) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal,wittRestricted_residue_kernel]
  exact surjectiveResidueKernel_le_jacobson _ _ k
    (wittFullToFiniteRestrictedMap p k n hn) (wittFullToFiniteRestrictedMap_surjective p k n hn)
    (wittRestrictedResidue p k) (wittFiniteTargetResidueHom p k n hn)
    (wittFiniteTargetResidueHom_full p k n hn) hfull

theorem wittFiniteTargetStepKernel_le_jacobson :
    RingHom.ker (wittFiniteTargetStepMap p k n hn) ≤
      Ring.jacobson (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) := by
  intro z hz
  apply wittFiniteTargetResidueHom_kernel_le_jacobson p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
  change wittFiniteTargetResidueHom p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) z=0
  rw [← wittFiniteTargetResidueHom_step p k n hn]
  have he : wittFiniteTargetStepMap p k n hn z=0 := hz
  rw [he,map_zero]
end VasiuICM
