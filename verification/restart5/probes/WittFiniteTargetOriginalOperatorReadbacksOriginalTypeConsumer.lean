import RequestProject.Reuse.WittFiniteTargetOriginalOperatorReadbacks
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

example :
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    let DB := wittFiniteTargetDividedFrobenius p k n hn hp
    ∀ (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
      (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
      (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
      (D : Q →ₛₗ[τ] P) (F : P →ₛₗ[τ] P),
    let R := normalCoordinateOriginalReduction A B f l t P e
    let RQ := normalCoordinateOriginalQReduction A B f I J l t P Q e hc hIJ
    (∀ q, R (idealNormalSubmoduleDivided A I σ DA l t U q) = D (RQ q)) →
    (∀ v, R (idealNormalFrobenius A σ (p:A) l t U v) = F (R v)) →
    let V := finiteCoordinateAutomorphismReduction A B f l t U
    (∀ q, e (idealNormalSubmoduleDivided B J τ DB l t V q) =
      D (normalCoordinateSubmoduleEquiv B P J l t Q e hc q)) ∧
    (∀ v, e (idealNormalFrobenius B τ (p:B) l t V v) = F (e v)) := by
  exact wittFiniteTargetOriginal_operator_readbacks p k n hn hp l t P
end VasiuICM
