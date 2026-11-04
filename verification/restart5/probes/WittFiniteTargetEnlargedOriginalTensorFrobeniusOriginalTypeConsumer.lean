import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorFrobenius

noncomputable section
namespace VasiuICM

example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type*) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let δA := wittFiniteTargetEnlargedDivided p k n hn hp
    let δB := wittFiniteTargetDividedFrobenius p k n hn hp
    ∀ (Q : Submodule A P) (r s : ℕ)
    (e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P)
    (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)))
    (U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)))
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (heD : ∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      e (idealNormalSubmoduleDivided A I σ δA (Fin r) (Fin s) U q) =
        D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q))
    (heF : ∀ v : (Fin r → A) × (Fin s → A),
      e (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (e v)),
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (∀ v : P, normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
      (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
    (∀ (b : B) (v : P), normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
      (ringHomTensorTmul A B f P b v) = τ b • ringHomTensorTmul A B f P 1 (F v)) :=
  wittFiniteTargetEnlargedOriginalTensor_frobenius_readbacks

end VasiuICM
