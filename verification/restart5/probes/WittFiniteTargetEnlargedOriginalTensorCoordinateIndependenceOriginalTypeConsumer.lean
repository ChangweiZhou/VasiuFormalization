import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorCoordinateIndependence

noncomputable section
namespace VasiuICM

example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type*) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P],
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
    ∀ (l : Type*) (t : Type*) (l2 : Type*) (t2 : Type*)
      [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
      (Q : Submodule A P)
      (e : ((l → A) × (t → A)) ≃ₗ[A] P)
      (e2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] P)
      (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
      (hc2 : Q.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion A I l2 t2))
      (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
      (U2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] ((l2 → A) × (t2 → A)))
      (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ q : LinearMap.range (idealNormalInclusion A I l t),
      e (idealNormalSubmoduleDivided A I σ δA l t U q) =
        D (normalCoordinateSubmoduleEquiv A P I l t Q e hc q)) →
    (∀ v : ((l → A) × (t → A)),
      e (idealNormalFrobenius A σ (p:A) l t U v) = F (e v)) →
    (∀ q : LinearMap.range (idealNormalInclusion A I l2 t2),
      e2 (idealNormalSubmoduleDivided A I σ δA l2 t2 U2 q) =
        D (normalCoordinateSubmoduleEquiv A P I l2 t2 Q e2 hc2 q)) →
    (∀ v : ((l2 → A) × (t2 → A)),
      e2 (idealNormalFrobenius A σ (p:A) l2 t2 U2 v) = F (e2 v)) →
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorFrobenius A B f l t P e τ (p:B) U =
      normalOriginalSourceTensorFrobenius A B f l2 t2 P e2 τ (p:B) U2 ∧
    normalOriginalSourceTensorDivided A B f I J l t P Q e hc hIJ hf τ δB U =
      normalOriginalSourceTensorDivided A B f I J l2 t2 P Q e2 hc2 hIJ hf τ δB U2 :=
  wittFiniteTargetEnlargedOriginal_tensorOperators_independent

end VasiuICM
