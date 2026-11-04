import RequestProject.Reuse.WittFiniteTargetNormalNativeMorphismLift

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
      let g0 := normalCoordinateMorphism B (ringHomTensorCarrier A B f P)
        (ringHomTensorCarrier A B f P') l t l' t'
        (normalOriginalSourceBaseChange A B f l t P e).symm
        (normalOriginalSourceBaseChange A B f l' t' P' e').symm g
      let gq0 := normalCoordinateQMorphism B (ringHomTensorCarrier A B f P)
        (ringHomTensorCarrier A B f P') J l t l' t'
        (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))
        (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))
        (normalOriginalSourceBaseChange A B f l t P e).symm
        (normalOriginalSourceBaseChange A B f l' t' P' e').symm
        (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf)
        (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l' t' P' Q' e' hQ' hIJ hf) gq
      let C := ((l → A) × (t → A))
      let C' := ((l' → A) × (t' → A))
      let Q0 := LinearMap.range (idealNormalInclusion A I l t)
      let Q0' := LinearMap.range (idealNormalInclusion A I l' t')
      ∃! fg : (C →ₗ[A] C') × (Q0 →ₗ[A] Q0'),
        (∀ q : Q0, (fg.2 q : C') = fg.1 (q:C)) ∧
        fg.1.comp (idealNormalSubmoduleDivided A I σ δA l t U) =
          (idealNormalSubmoduleDivided A I σ δA l' t' U').comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius A σ (p:A) l t U) =
          (idealNormalFrobenius A σ (p:A) l' t' U').comp fg.1 ∧
        (∀ v : C, finiteCoordinateReduction A B f l' t' (fg.1 v) =
          g0 (finiteCoordinateReduction A B f l t v)) ∧
        (∀ q : Q0, idealNormalSubmoduleReduction A B f I J l' t' hIJ (fg.2 q) =
          gq0 (idealNormalSubmoduleReduction A B f I J l t hIJ q)) :=
  wittFiniteTargetNormal_existsUnique_nativeMorphism_lift

end VasiuICM
