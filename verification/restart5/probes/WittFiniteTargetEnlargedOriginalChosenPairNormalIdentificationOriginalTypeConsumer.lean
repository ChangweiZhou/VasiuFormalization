import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalChosenPairNormalIdentification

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
    ∀ (hproj : Module.Projective (A ⧸ I) (P ⧸ Q)),
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    ∀ (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v),
    ∀ (hD : Submodule.span A (Set.range D) = ⊤),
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
      (normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U,
        normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U) =
      wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P Q hIP hproj D F hact hD :=
  wittFiniteTargetEnlargedOriginal_exists_chosenPair_normalIdentification

end VasiuICM
