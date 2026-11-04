import RequestProject.Reuse.IdealNormalSubmoduleOperators
import RequestProject.Reuse.WittFiniteTargetEnlargedGenerator

noncomputable section
namespace VasiuICM
universe uK uL uT

def wittFiniteTargetEnlargedNormalDivided :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)),
      (LinearMap.range (idealNormalInclusion A I l t)) →ₛₗ[σ] ((l → A) × (t → A)) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t] => by
    intro A I σ δ U
    exact idealNormalSubmoduleDivided A I σ δ l t U

def wittFiniteTargetEnlargedNormalFrobenius :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)),
      ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t] => by
    intro A I σ δ U
    exact idealNormalFrobenius A σ (p:A) l t U

end VasiuICM
