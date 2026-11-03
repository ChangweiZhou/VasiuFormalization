import RequestProject.Reuse.WittFiniteTargetStepReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteStepKernelLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)

local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Bn1" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

local notation "In" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "In1" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))

def wittFiniteTargetStepKernelMap : In1 →ₛₗ[wittFiniteTargetStepMap p k n hn] In where
  toFun z := ⟨wittFiniteTargetStepMap p k n hn (z:Bn1), by
    change wittFiniteTargetConstantCoeff p k n hn (wittFiniteTargetStepMap p k n hn (z:Bn1)) = 0
    rw [wittFiniteTargetStepMap_constantCoeff]
    have hz : wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) (z:Bn1)=0 := z.property
    rw [hz,map_zero]⟩
  map_add' z w := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a z := by
    apply Subtype.ext
    exact map_mul (wittFiniteTargetStepMap p k n hn) a (z:Bn1)

theorem wittFiniteTargetStepKernelMap_coe (z : In1) :
    (wittFiniteTargetStepKernelMap p k n hn z : Bn) = wittFiniteTargetStepMap p k n hn (z:Bn1) := rfl

theorem wittFiniteTargetStepMap_divided (hp : 3≤p) (z : In1) :
    wittFiniteTargetStepMap p k n hn
      (wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp z) =
        wittFiniteTargetDividedFrobenius p k n hn hp (wittFiniteTargetStepKernelMap p k n hn z) := by
  apply Subtype.ext
  apply WittVector.ext
  intro i
  rfl
end VasiuICM
