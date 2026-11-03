import RequestProject.Reuse.WittFiniteTargetEnlargedKernel
import RequestProject.Reuse.WittFiniteTargetEnlargedDivided

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "Bdown" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Iup" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "Idown" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)

def wittFiniteTargetEnlargedStepMap :
    ↥(Iup ⊔ K) →ₛₗ[wittFiniteTargetStepMap p k n hn] Idown where
  toFun x := ⟨wittFiniteTargetStepMap p k n hn (x:Bup), by
    have hx := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).le x.property
    exact hx⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (wittFiniteTargetStepMap p k n hn) (x:Bup) (y:Bup)
  map_smul' a x := by
    apply Subtype.ext
    exact map_mul (wittFiniteTargetStepMap p k n hn) a (x:Bup)

theorem wittFiniteTargetEnlargedStepMap_coe (x : ↥(Iup ⊔ K)) :
    (wittFiniteTargetEnlargedStepMap p k n hn hp x : Bdown) =
      wittFiniteTargetStepMap p k n hn (x:Bup) := rfl

end VasiuICM
