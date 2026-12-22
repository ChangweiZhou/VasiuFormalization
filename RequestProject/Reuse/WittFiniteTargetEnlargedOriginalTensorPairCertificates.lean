import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorWindowCertificates
import RequestProject.Reuse.NativeTensorOperatorPairUnique

noncomputable section
namespace VasiuICM
universe uK uP

theorem wittFiniteTargetEnlargedOriginal_tensorPair_certificates_of_readbacks :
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
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v) →
    Submodule.span A (Set.range D) = ⊤ →
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let τ := wittFiniteTargetFrobenius p k n hn
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let δB := wittFiniteTargetDividedFrobenius p k n hn hp
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (ops : ((ringHomTensorCarrier A B f P) →ₛₗ[τ] (ringHomTensorCarrier A B f P)) × ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] (ringHomTensorCarrier A B f P))),
      (∀ v : P, ops.1 (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ q : Q, ops.2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        ringHomTensorTmul A B f P 1 (D q)) →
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
    intro ops hpure
    have hnormal := wittFiniteTargetEnlargedOriginal_exists_tensorWindowCertificates
      p k n hn hp P Q hIP hproj D F hact hD
    obtain ⟨r,s,e,hc,U,heD,heF,hcert⟩ := hnormal
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    obtain ⟨hFpure,hDpure,hFscaled,hDscaled,hcontain,hactB,hspan,hfinite,hfree,hprojective,hquot⟩ := hcert
    have hFeq : ops.1 = normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U := by
      apply ringHomTensorSemilinear_ext_tmul_one A B f P (ringHomTensorCarrier A B f P) τ
      intro v
      exact (hpure.1 v).trans (hFpure v).symm
    have hDeq : ops.2 = normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U := by
      apply normalOriginalSourceTensorHodgeSemilinear_ext_generator
        A B f P (ringHomTensorCarrier A B f P) τ Q
      intro q
      apply Eq.trans (hpure.2 q)
      symm
      exact normalOriginalSourceTensorDivided_generator (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) q
    refine ⟨hcontain, hpure.1, hpure.2, ?_, ?_, ?_, ?_, hfinite, hfree, hprojective, ?_⟩
    · intro b v
      have hb : b • ringHomTensorTmul A B f P 1 v = ringHomTensorTmul A B f P b v := by
        simpa only [mul_one] using! ringHomTensorTarget_smul A B f P b 1 v
      exact (congrArg (fun x => ops.1 x) hb.symm).trans
        (semilinear_map_smul_eq_of_eq (hpure.1 v))
    · intro b q
      apply semilinear_map_smul_eq_of_eq
      exact hpure.2 q
    · intro a v q hq
      exact (DFunLike.congr_fun hDeq q).trans
        ((normalOriginalSourceTensorOperators_ideal_action
          A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB (p:B) U
          (wittFiniteTargetDividedFrobenius_relation p k n hn hp) a v q hq).trans (congrArg (fun x => δB a • x) (DFunLike.congr_fun hFeq v)).symm)
    · exact (congrArg (fun d : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] (ringHomTensorCarrier A B f P) => Submodule.span B (Set.range d)) hDeq).trans
        (normalOriginalSourceTensorDivided_span
          A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U
          (wittFiniteTargetVOne p k n hn hp)
          (wittFiniteTargetDividedFrobenius_VOne p k n hn hp))
    · exact hquot

end VasiuICM
