import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalChosenPairComparison
import RequestProject.Reuse.WittFiniteTargetEnlargedNormalTypedOperators
import RequestProject.Reuse.WittFiniteTargetEnlargedNormalOriginalWindowCertificates
import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorChosenPair
import RequestProject.Reuse.NormalCoordinateOriginalTensorOperatorComparison

noncomputable section
namespace VasiuICM
universe uK uL uT uP

def wittFiniteTargetNormalLift_chosen_comparison_cachedProposition
  (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P] : Prop :=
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
      ∃ hIP : I • (⊤ : Submodule A ((l → A) × (t → A))) ≤ (LinearMap.range (idealNormalInclusion A I l t)),
      letI := originalSubmoduleQuotientModule A ((l → A) × (t → A)) I (LinearMap.range (idealNormalInclusion A I l t)) hIP
      ∃ hproj : Module.Projective (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))),
      ∃ hact : ∀ (a : I) (v : ((l → A) × (t → A))) (q : (LinearMap.range (idealNormalInclusion A I l t))), (q : ((l → A) × (t → A))) = (a : A) • v → wittFiniteTargetEnlargedNormalDivided p k n hn hp l t U q = δA a • wittFiniteTargetEnlargedNormalFrobenius p k n hn hp l t U v,
      ∃ hspan : Submodule.span A (Set.range (wittFiniteTargetEnlargedNormalDivided p k n hn hp l t U)) = ⊤,
      letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
      letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
      letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
      letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
      let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)) hIP hproj (wittFiniteTargetEnlargedNormalDivided p k n hn hp l t U) (wittFiniteTargetEnlargedNormalFrobenius p k n hn hp l t U) hact hspan;
      (normalCoordinateOriginalBaseChange A B f l t P e).toLinearMap.comp ops.1 = F.comp (normalCoordinateOriginalBaseChange A B f l t P e).toLinearMap ∧
      (normalCoordinateOriginalBaseChange A B f l t P e).toLinearMap.comp ops.2 = D.comp (normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hc hIJ hf).toLinearMap

theorem wittFiniteTargetNormalLift_chosen_comparison
  (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P] :
  wittFiniteTargetNormalLift_chosen_comparison_cachedProposition p k n hn hp l t P := by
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
    intro Q e hc D F U hRD hRF
    letI : Module.Finite A ((l → A) × (t → A)) := Module.Finite.of_basis ((Pi.basisFun A l).prod (Pi.basisFun A t))
    letI : Module.Free A ((l → A) × (t → A)) := Module.Free.of_basis ((Pi.basisFun A l).prod (Pi.basisFun A t))
    letI : Module.Projective A ((l → A) × (t → A)) := inferInstance
    have hupper := wittFiniteTargetEnlargedNormal_originalWindow_certificates p k n hn hp l t U
    obtain ⟨hfinite,hfree,hprojective,hIP,hqfinite,hqfree,hproj,hact,hspan⟩ := hupper
    refine ⟨hIP, hproj, hact, hspan, ?_⟩
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    intro ops
    apply wittFiniteTargetEnlargedOriginal_chosenPair_comparison
      p k n hn hp ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)) hIP hproj (wittFiniteTargetEnlargedNormalDivided p k n hn hp l t U) (wittFiniteTargetEnlargedNormalFrobenius p k n hn hp l t U) hact hspan
      P Q F D (normalCoordinateOriginalReduction A B f l t P e) (normalCoordinateOriginalQReduction A B f I J l t P Q e hc hIJ) hRF hRD (normalCoordinateOriginalBaseChange A B f l t P e) (normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hc hIJ hf)
    · intro v
      simpa only [one_smul] using! normalCoordinateOriginalBaseChange_tmul A B f l t P e 1 v
    · intro q
      exact normalCoordinateOriginalTensorHodgeEquiv_tmul_one A B f I J l t P Q e hc hIJ hf q

end VasiuICM
