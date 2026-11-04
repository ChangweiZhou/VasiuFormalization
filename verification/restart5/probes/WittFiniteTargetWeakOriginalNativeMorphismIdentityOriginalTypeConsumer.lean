import RequestProject.Reuse.WittFiniteTargetWeakOriginalNativeMorphismIdentity

noncomputable section
namespace VasiuICM

example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type*)
  [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δA := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q),
    letI := originalSubmoduleQuotientModule A P I Q hIP
    ∀ (hproj : Module.Projective (A ⧸ I) (P ⧸ Q))
      (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
      (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δA a • F v)
      (hspan : Submodule.span A (Set.range D) = ⊤),
    let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P Q hIP hproj D F hact hspan
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    let IsIdentityLift := fun uv : (P →ₗ[A] P) × (Q →ₗ[A] Q) =>
      (∀ q : Q, (uv.2 q : P) = uv.1 (q:P)) ∧
      (∀ q : Q, uv.1 (D q) = D (uv.2 q)) ∧
      (∀ v : P, uv.1 (F v) = F (uv.1 v)) ∧
      ringHomTensorMap A B f P P uv.1 = LinearMap.id ∧
      ∃ hu : ∀ q : Q, uv.1 (q:P) ∈ Q,
        normalOriginalSourceTensorHodgeMorphism A B f P P Q Q uv.1 hu = LinearMap.id
    ∀ uv : (P →ₗ[A] P) × (Q →ₗ[A] Q),
      IsIdentityLift uv ↔ uv = (LinearMap.id, LinearMap.id) :=
  wittFiniteTargetWeakOriginal_nativeMorphism_identity_iff

end VasiuICM
