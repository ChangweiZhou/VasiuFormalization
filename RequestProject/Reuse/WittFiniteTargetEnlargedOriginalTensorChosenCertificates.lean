import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorChosenPair
import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorPairCertificates

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedOriginal_tensorOperatorPair_certificates"

noncomputable section
namespace VasiuICM
universe uK uP

theorem wittFiniteTargetEnlargedOriginal_tensorOperatorPair_certificates :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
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
    ∀ (hproj : Module.Projective (A ⧸ I) (P ⧸ Q)),
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    ∀ (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v),
    ∀ (hD : Submodule.span A (Set.range D) = ⊤),
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let τ := wittFiniteTargetFrobenius p k n hn
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let δB := wittFiniteTargetDividedFrobenius p k n hn hp
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P Q hIP hproj D F hact hD;
    ∃ hcontain : J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)) ≤ LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
      (∀ v : P, ops.1
        (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ q : Q, ops.2
        (normalOriginalSourceTensorHodgeGenerator A B f P Q q) = ringHomTensorTmul A B f P 1 (D q)) ∧
      (∀ (b : B) (v : P), ops.1
        (ringHomTensorTmul A B f P b v) = τ b • ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ (b : B) (q : Q), ops.2
        (b • normalOriginalSourceTensorHodgeGenerator A B f P Q q) = τ b • ringHomTensorTmul A B f P 1 (D q)) ∧
      (∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)),
        (q : ringHomTensorCarrier A B f P) = (a : B) • v →
        ops.2 q = δB a • ops.1 v) ∧
      Submodule.span B (Set.range (ops.2)) = ⊤ ∧
      Module.Finite B (ringHomTensorCarrier A B f P) ∧
      Module.Free B (ringHomTensorCarrier A B f P) ∧
      Module.Projective B (ringHomTensorCarrier A B f P) ∧
      letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
        (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) hcontain
      Module.Finite (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ∧
      Module.Free (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ∧
      Module.Projective (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P] => by
    intro A I σ δ Q hIP
    letI := originalSubmoduleQuotientModule A P I Q hIP
    intro hproj D F hact hD
    intro B f τ J δB
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    intro ops
    apply wittFiniteTargetEnlargedOriginal_tensorPair_certificates_of_readbacks
      p k n hn hp P Q hIP hproj D F hact hD ops
    exact wittFiniteTargetEnlargedOriginal_tensorOperatorPair_spec p k n hn hp P Q hIP hproj D F hact hD

end VasiuICM
