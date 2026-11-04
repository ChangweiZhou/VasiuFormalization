import RequestProject.Reuse.WittFiniteTargetWeakOriginalWindowLift
import RequestProject.Reuse.WittFiniteTargetNormalLiftChosenComparison

noncomputable section
namespace VasiuICM
universe uK uP

def wittFiniteTargetWeakOriginalWindow_exists_chosenLiftComparison_cachedProposition
  (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) P] : Prop :=
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    letI chosenLiftUpperRing : CommRing A := inferInstance
    letI chosenLiftLowerRing : CommRing B := inferInstance
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let τ := wittFiniteTargetFrobenius p k n hn
    let F1 := wittFiniteTargetDividedFrobenius p k n hn hp
    ∀ (Q : Submodule B P) (hIP : J • (⊤ : Submodule B P) ≤ Q),
    letI := originalSubmoduleQuotientModule B P J Q hIP
    Module.Projective (B ⧸ J) (P ⧸ Q) →
    ∀ (D : Q →ₛₗ[τ] P) (F : P →ₛₗ[τ] P),
    (∀ (a : ↥J) (v : P) (q : Q), (q:P) = (a:B) • v → D q = F1 a • F v) →
    Submodule.span B (Set.range D) = ⊤ →
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    ∃ r s : ℕ, ∃ e : ((Fin r → B) × (Fin s → B)) ≃ₗ[B] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      letI chosenLiftNormalModule : Module A ((Fin r → A) × (Fin s → A)) := inferInstance
      letI chosenLiftHodgeModule : Module A (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s))) := inferInstance
      let R := normalCoordinateOriginalReduction A B f (Fin r) (Fin s) P e
      let RQ := normalCoordinateOriginalQReduction A B f I J (Fin r) (Fin s) P Q e hc hIJ
      (∀ q, R (idealNormalSubmoduleDivided A I σ DA (Fin r) (Fin s) U q) = D (RQ q)) ∧
      (∀ v, R (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (R v)) ∧
      Q.comap R = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)) ∧
      Function.Surjective R ∧ Function.Surjective RQ ∧
      letI : Module.Finite A (((Fin r) → A) × ((Fin s) → A)) := Module.Finite.of_basis ((Pi.basisFun A (Fin r)).prod (Pi.basisFun A (Fin s)))
      letI : Module.Free A (((Fin r) → A) × ((Fin s) → A)) := Module.Free.of_basis ((Pi.basisFun A (Fin r)).prod (Pi.basisFun A (Fin s)))
      letI : Module.Projective A (((Fin r) → A) × ((Fin s) → A)) := inferInstance
      ∃ hIP : I • (⊤ : Submodule A (((Fin r) → A) × ((Fin s) → A))) ≤ (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s))),
      letI := originalSubmoduleQuotientModule A (((Fin r) → A) × ((Fin s) → A)) I (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s))) hIP
      ∃ hproj : Module.Projective (A ⧸ I) ((((Fin r) → A) × ((Fin s) → A)) ⧸ (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)))),
      ∃ hact : ∀ (a : I) (v : (((Fin r) → A) × ((Fin s) → A))) (q : (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)))), (q : (((Fin r) → A) × ((Fin s) → A))) = (a : A) • v → idealNormalSubmoduleDivided A I σ DA (Fin r) (Fin s) U q = DA a • idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v,
      ∃ hspan : Submodule.span A (Set.range (idealNormalSubmoduleDivided A I σ DA (Fin r) (Fin s) U)) = ⊤,
      letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)))
      letI := ringHomTensorAddCommGroup A B f (((Fin r) → A) × ((Fin s) → A))
      letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)))
      letI := ringHomTensorTargetModule A B f (((Fin r) → A) × ((Fin s) → A))
      let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp (((Fin r) → A) × ((Fin s) → A)) (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s))) hIP hproj (idealNormalSubmoduleDivided A I σ DA (Fin r) (Fin s) U) (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U) hact hspan;
      (normalCoordinateOriginalBaseChange A B f (Fin r) (Fin s) P e).toLinearMap.comp ops.1 = F.comp (normalCoordinateOriginalBaseChange A B f (Fin r) (Fin s) P e).toLinearMap ∧
      (normalCoordinateOriginalBaseChange A B f (Fin r) (Fin s) P e).toLinearMap.comp ops.2 = D.comp (normalCoordinateOriginalTensorHodgeEquiv A B f I J (Fin r) (Fin s) P Q e hc hIJ hf).toLinearMap

theorem wittFiniteTargetWeakOriginalWindow_exists_chosenLiftComparison
  (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) P] :
  wittFiniteTargetWeakOriginalWindow_exists_chosenLiftComparison_cachedProposition p k n hn hp P := by
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    letI chosenLiftUpperRing : CommRing A := inferInstance
    letI chosenLiftLowerRing : CommRing B := inferInstance
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let τ := wittFiniteTargetFrobenius p k n hn
    let F1 := wittFiniteTargetDividedFrobenius p k n hn hp
    intro Q hIP
    letI := originalSubmoduleQuotientModule B P J Q hIP
    intro hproj D F hact hD
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    have hlift := wittFiniteTargetWeakOriginalWindow_exists_lift
      p k n hn hp P Q hIP hproj D F hact hD
    obtain ⟨r,s,e,hc,U,hRD,hRF,hpre,hRsur,hRQsur⟩ := hlift
    letI chosenLiftNormalModule : Module A ((Fin r → A) × (Fin s → A)) := inferInstance
    letI chosenLiftHodgeModule : Module A (LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s))) := inferInstance
    refine ⟨r,s,e,hc,U,hRD,hRF,hpre,hRsur,hRQsur,?_⟩
    exact wittFiniteTargetNormalLift_chosen_comparison
      p k n hn hp (Fin r) (Fin s) P Q e hc D F U hRD hRF

end VasiuICM
