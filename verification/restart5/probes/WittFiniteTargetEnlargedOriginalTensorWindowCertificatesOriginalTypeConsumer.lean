import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorWindowCertificates

noncomputable section
namespace VasiuICM

example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type*) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q),
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v) →
    Submodule.span A (Set.range D) = ⊤ →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
        e (idealNormalSubmoduleDivided A I σ δ (Fin r) (Fin s) U q) =
          D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v : (Fin r → A) × (Fin s → A),
        e (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (e v)) ∧
      let B := wittFiniteTargetRestrictedSubring p k n hn
      let f := wittFiniteTargetStepMap p k n hn
      let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
      let τ := wittFiniteTargetFrobenius p k n hn
      let δB := wittFiniteTargetDividedFrobenius p k n hn hp
      let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
      let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
      letI := ringHomTensorAddCommGroup A B f Q
      letI := ringHomTensorAddCommGroup A B f P
      letI := ringHomTensorTargetModule A B f Q
      letI := ringHomTensorTargetModule A B f P
      (∀ v : P, normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
        (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ q : Q, normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U
        (normalOriginalSourceTensorHodgeGenerator A B f P Q q) = ringHomTensorTmul A B f P 1 (D q)) ∧
      (∀ (b : B) (v : P), normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
        (ringHomTensorTmul A B f P b v) = τ b • ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ (b : B) (q : Q), normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U
        (b • normalOriginalSourceTensorHodgeGenerator A B f P Q q) = τ b • ringHomTensorTmul A B f P 1 (D q)) ∧
      (J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)) ≤ LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) ∧
      (∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)),
        (q : ringHomTensorCarrier A B f P) = (a : B) • v →
        normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U q = δB a • normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U v) ∧
      Submodule.span B (Set.range (normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U)) = ⊤ ∧
      Module.Finite B (ringHomTensorCarrier A B f P) ∧
      Module.Free B (ringHomTensorCarrier A B f P) ∧
      Module.Projective B (ringHomTensorCarrier A B f P) ∧
      letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
        (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J (Fin r) (Fin s) P Q e hc hIJ hf)
      Module.Finite (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ∧
      Module.Free (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ∧
      Module.Projective (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) :=
  wittFiniteTargetEnlargedOriginal_exists_tensorWindowCertificates

end VasiuICM
