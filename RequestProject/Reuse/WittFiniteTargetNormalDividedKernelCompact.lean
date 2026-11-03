import RequestProject.Reuse.IdealNormalKernelCoordinates
import RequestProject.Reuse.WittFiniteTargetKernelScalarReadback
import RequestProject.Reuse.WittFiniteTargetRelativeRelation

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

variable (l t : Type*)
local notation "P" => ((l → B) × (t → B))

/-- Type-level sharing of the same ideal, inclusion proof and operators.
This does not replace any carrier or instance. -/
theorem wittFiniteTargetNormalDivided_kernel_coordinates_compact :
    let H : Ideal B := I ⊔ K
    let hKI : K ≤ H := le_sup_right
    let D0 : H →ₛₗ[σ] B := wittFiniteTargetEnlargedDivided p k n hn hp
    let T0 : K →ₛₗ[σ] K := wittFiniteTargetRelativeDivided p k n hn
    ∀ (U : P ≃ₗ[B] P) (x : (l → K) × (t → K)),
      idealNormalSubmoduleDivided B H σ D0 l t U
          (idealNormalKernelSubmoduleVector B H K hKI l t x) =
        U (fun i => (p:B) * (T0 (x.1 i) : B), fun j => (T0 (x.2 j) : B)) := by
  dsimp only
  intro U x
  exact idealNormalSubmoduleDivided_kernel_coordinates B p (I ⊔ K) K le_sup_right σ
    (wittFiniteTargetEnlargedDivided p k n hn hp) (wittFiniteTargetRelativeDivided p k n hn) l t
    (wittFiniteTargetRelativeDivided_frobenius_relation p k n hn)
    (wittFiniteTargetEnlargedDivided_kernel_inclusion p k n hn hp) U x

end VasiuICM
