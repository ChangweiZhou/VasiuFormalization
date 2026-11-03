-- No-export readback probe only. Run without -o after Compact has a verified named export.
-- Exact original statement below; acceptance is not a production export of that old declaration.
import RequestProject.Reuse.WittFiniteTargetNormalDividedKernelCompact

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "D" => wittFiniteTargetEnlargedDivided p k n hn hp
local notation "T" => wittFiniteTargetRelativeDivided p k n hn

variable (l t : Type*)
local notation "P" => ((l → B) × (t → B))

example
    (U : P ≃ₗ[B] P) (x : (l → K) × (t → K)) :
    idealNormalSubmoduleDivided B (I ⊔ K) σ D l t U
        (idealNormalKernelSubmoduleVector B (I ⊔ K) K le_sup_right l t x) =
      U (fun i => (p:B) * (T (x.1 i) : B), fun j => (T (x.2 j) : B)) := by
  exact wittFiniteTargetNormalDivided_kernel_coordinates_compact p k n hn hp l t U x

#print axioms VasiuICM.wittFiniteTargetNormalDivided_kernel_coordinates_compact
end VasiuICM
