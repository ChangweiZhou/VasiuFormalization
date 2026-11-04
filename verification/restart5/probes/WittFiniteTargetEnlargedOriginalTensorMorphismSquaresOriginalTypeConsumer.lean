import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorMorphismSquares

noncomputable section
namespace VasiuICM

example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type*) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  (P' : Type*) [AddCommGroup P']
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P'],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q),
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ (a : I) (v : P) (q : Q), (q : P) = (a : A) • v → D q = δ a • F v) →
    Submodule.span A (Set.range D) = ⊤ →
    ∀ (Q' : Submodule A P') (hIP' : I • (⊤ : Submodule A P') ≤ Q'),
    letI := originalSubmoduleQuotientModule A P' I Q' hIP'
    Module.Projective (A ⧸ I) (P' ⧸ Q') →
    ∀ (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P'),
    (∀ (a : I) (v : P') (q : Q'), (q : P') = (a : A) • v → D' q = δ a • F' v) →
    Submodule.span A (Set.range D') = ⊤ →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
    ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
    ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
    ∃ r' s' : ℕ, ∃ e' : ((Fin r' → A) × (Fin s' → A)) ≃ₗ[A] P',
    ∃ hc' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r') (Fin s')),
    ∃ U' : ((Fin r' → A) × (Fin s' → A)) ≃ₗ[A] ((Fin r' → A) × (Fin s' → A)),
    (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      e (idealNormalSubmoduleDivided A I σ δ (Fin r) (Fin s) U q) =
        D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
    (∀ v : ((Fin r → A) × (Fin s → A)), e (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (e v)) ∧
    (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r') (Fin s')),
      e' (idealNormalSubmoduleDivided A I σ δ (Fin r') (Fin s') U' q) =
        D' (normalCoordinateSubmoduleEquiv A P' I (Fin r') (Fin s') Q' e' hc' q)) ∧
    (∀ v : ((Fin r' → A) × (Fin s' → A)), e' (idealNormalFrobenius A σ (p:A) (Fin r') (Fin s') U' v) = F' (e' v)) ∧
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let τ := wittFiniteTargetFrobenius p k n hn
    let δB := wittFiniteTargetDividedFrobenius p k n hn hp
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')
      (gq : Q →ₗ[A] Q') (hcoe : ∀ q : Q, (gq q : P') = g (q : P)),
      (∀ q, g (D q) = D' (gq q)) → (∀ v, g (F v) = F' (g v)) →
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        ringHomTensorMap A B f P P' g (normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U q) = normalOriginalSourceTensorDivided A B f I J (Fin r') (Fin s') P' Q' e' hc' hIJ hf τ δB U' (normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg q)) ∧
      (∀ v : ringHomTensorCarrier A B f P,
        ringHomTensorMap A B f P P' g (normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U v) = normalOriginalSourceTensorFrobenius A B f (Fin r') (Fin s') P' e' τ (p:B) U' (ringHomTensorMap A B f P P' g v)) :=
  wittFiniteTargetEnlargedOriginal_exists_tensorMorphismSquares

end VasiuICM
