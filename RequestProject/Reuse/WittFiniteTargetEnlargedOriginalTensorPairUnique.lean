import RequestProject.Reuse.NativeTensorOperatorPairUnique
import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorWindowCertificates

noncomputable section
namespace VasiuICM
universe uK uP

theorem wittFiniteTargetEnlargedOriginal_existsUnique_tensorOperatorPair :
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
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∃! ops : ((ringHomTensorCarrier A B f P) →ₛₗ[τ] (ringHomTensorCarrier A B f P)) × ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] (ringHomTensorCarrier A B f P)),
      (∀ v : P, ops.1 (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ q : Q, ops.2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        ringHomTensorTmul A B f P 1 (D q)) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P] => by
    intro A I σ δ Q hIP
    letI := originalSubmoduleQuotientModule A P I Q hIP
    intro hproj D F hact hD
    intro B f τ
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    apply nativeTensorOperatorPair_existsUnique_of_exists A B f P Q τ σ F D
    have hnormal := wittFiniteTargetEnlargedOriginal_exists_tensorWindowCertificates
      p k n hn hp P Q hIP hproj D F hact hD
    obtain ⟨r,s,e,hc,U,heD,heF,hcert⟩ := hnormal
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let δB := wittFiniteTargetDividedFrobenius p k n hn hp
    have hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    have hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    refine ⟨⟨normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U,
      normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U⟩, ?_, ?_⟩
    · intro v
      exact normalOriginalSourceTensorFrobenius_tmul_one (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) v
    · intro q
      exact normalOriginalSourceTensorDivided_generator (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) q

end VasiuICM
