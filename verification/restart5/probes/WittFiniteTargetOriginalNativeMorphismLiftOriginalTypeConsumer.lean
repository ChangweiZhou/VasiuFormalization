import RequestProject.Reuse.WittFiniteTargetOriginalNativeMorphismLift

noncomputable section
namespace VasiuICM

example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type*) (t : Type*) (l' : Type*) (t' : Type*)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [AddCommGroup P'] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P'],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let δA := wittFiniteTargetEnlargedDivided p k n hn hp
    let δB := wittFiniteTargetDividedFrobenius p k n hn hp
    ∀ (Q : Submodule A P) (Q' : Submodule A P')
      (e : ((l → A) × (t → A)) ≃ₗ[A] P)
      (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
      (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
      (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
      (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
      (U' : ((l' → A) × (t' → A)) ≃ₗ[A] ((l' → A) × (t' → A))),
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
      (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P')
      (heD : ∀ q, e (idealNormalSubmoduleDivided A I σ δA l t U q) =
        D (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))
      (heF : ∀ v, e (idealNormalFrobenius A σ (p:A) l t U v) = F (e v))
      (heD' : ∀ q, e' (idealNormalSubmoduleDivided A I σ δA l' t' U' q) =
        D' (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ' q))
      (heF' : ∀ v, e' (idealNormalFrobenius A σ (p:A) l' t' U' v) = F' (e' v)),
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P')
      (gq : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B]
        (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))),
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        (gq q : ringHomTensorCarrier A B f P') = g (q : ringHomTensorCarrier A B f P)) →
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        g (normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U q) =
        normalOriginalSourceTensorDivided A B f I J l' t' P' Q' e' hQ' hIJ hf τ δB U' (gq q)) →
      (∀ v : ringHomTensorCarrier A B f P,
        g (normalOriginalSourceTensorFrobenius A B f l t P e τ (p:B) U v) =
        normalOriginalSourceTensorFrobenius A B f l' t' P' e' τ (p:B) U' (g v)) →
      ∃! uv : (P →ₗ[A] P') × (Q →ₗ[A] Q'),
        (∀ q : Q, (uv.2 q : P') = uv.1 (q:P)) ∧
        (∀ q : Q, uv.1 (D q) = D' (uv.2 q)) ∧
        (∀ v : P, uv.1 (F v) = F' (uv.1 v)) ∧
        ringHomTensorMap A B f P P' uv.1 = g ∧
        ∃ hu : ∀ q : Q, uv.1 (q:P) ∈ Q',
          normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' uv.1 hu = gq :=
  wittFiniteTargetOriginal_existsUnique_nativeMorphism_lift

end VasiuICM
