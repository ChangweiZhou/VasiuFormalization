import RequestProject.Reuse.WittFiniteTargetNormalLiftChosenInverseComparison

noncomputable section
namespace VasiuICM
example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let δA := wittFiniteTargetEnlargedDivided p k n hn hp
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    letI chosenComparisonUpperRing : CommRing A := inferInstance
    letI chosenComparisonLowerRing : CommRing B := inferInstance
    letI chosenComparisonNormalModule : Module A ((l → A) × (t → A)) := inferInstance
    letI chosenComparisonHodgeModule : Module A (LinearMap.range (idealNormalInclusion A I l t)) := inferInstance
    ∀ (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
      (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
      (D : Q →ₛₗ[τ] P) (F : P →ₛₗ[τ] P) (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))),
      (∀ q : (LinearMap.range (idealNormalInclusion A I l t)), normalCoordinateOriginalReduction A B f l t P e (wittFiniteTargetEnlargedNormalDivided p k n hn hp l t U q) = D (normalCoordinateOriginalQReduction A B f I J l t P Q e hc hIJ q)) →
      (∀ v : ((l → A) × (t → A)), normalCoordinateOriginalReduction A B f l t P e (wittFiniteTargetEnlargedNormalFrobenius p k n hn hp l t U v) = F (normalCoordinateOriginalReduction A B f l t P e v)) →
      letI : Module.Finite A ((l → A) × (t → A)) := Module.Finite.of_basis ((Pi.basisFun A l).prod (Pi.basisFun A t))
      letI : Module.Free A ((l → A) × (t → A)) := Module.Free.of_basis ((Pi.basisFun A l).prod (Pi.basisFun A t))
      letI : Module.Projective A ((l → A) × (t → A)) := inferInstance
      ∀ (hIP : I • (⊤ : Submodule A ((l → A) × (t → A))) ≤ (LinearMap.range (idealNormalInclusion A I l t))),
      letI := originalSubmoduleQuotientModule A ((l → A) × (t → A)) I (LinearMap.range (idealNormalInclusion A I l t)) hIP
      ∀ (hproj : Module.Projective (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t)))),
      ∀ (hact : ∀ (a : I) (v : ((l → A) × (t → A))) (q : (LinearMap.range (idealNormalInclusion A I l t))), (q : ((l → A) × (t → A))) = (a : A) • v → wittFiniteTargetEnlargedNormalDivided p k n hn hp l t U q = δA a • wittFiniteTargetEnlargedNormalFrobenius p k n hn hp l t U v),
      ∀ (hspan : Submodule.span A (Set.range (wittFiniteTargetEnlargedNormalDivided p k n hn hp l t U)) = ⊤),
      letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
      letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
      letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
      letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
      let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)) hIP hproj (wittFiniteTargetEnlargedNormalDivided p k n hn hp l t U) (wittFiniteTargetEnlargedNormalFrobenius p k n hn hp l t U) hact hspan;
      (∀ q : Q, ((normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hc hIJ hf).symm q : ringHomTensorCarrier A B f ((l → A) × (t → A))) = (normalCoordinateOriginalBaseChange A B f l t P e).symm (q : P)) ∧
      (∀ v : P, (normalCoordinateOriginalBaseChange A B f l t P e).symm (F v) = ops.1 ((normalCoordinateOriginalBaseChange A B f l t P e).symm v)) ∧
      (∀ q : Q, (normalCoordinateOriginalBaseChange A B f l t P e).symm (D q) = ops.2 ((normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hc hIJ hf).symm q)) :=
  wittFiniteTargetNormalLift_chosen_inverse_comparison
end VasiuICM
