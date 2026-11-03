import RequestProject.Reuse.IdealNormalKernelCoordinates
import RequestProject.Reuse.WittFiniteTargetRelativeRelation

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "T" => wittFiniteTargetRelativeDivided p k n hn

variable (l t : Type*)
local notation "P" => ((l → B) × (t → B))

theorem wittFiniteTargetNormalFrobenius_kernel_coordinates
    (U : P ≃ₗ[B] P) (x : (l → K) × (t → K)) :
    idealNormalFrobenius B σ (p:B) l t U (idealNormalKernelVector B K l t x) =
      U (fun i => (p:B)^2 * (T (x.1 i) : B),
        fun j => (p:B) * (T (x.2 j) : B)) := by
  exact idealNormalFrobenius_kernel_coordinates B p K σ T l t
    (wittFiniteTargetRelativeDivided_frobenius_relation p k n hn) U x

end VasiuICM
