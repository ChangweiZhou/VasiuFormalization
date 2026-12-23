import RequestProject.Reuse.WittFiniteTargetOriginalNativeMorphismLift
import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalChosenPairNormalIdentification

-- UNCOMPILED_DEPENDS_ON_UNACCEPTED_ACTUAL_ORIGINAL_NATIVE_LIFT
noncomputable section
namespace VasiuICM
universe uK uP uP2

universe uCoherence
private theorem nativeLift_private_canonicalSubring_commSemiring_coherence
    (R : Type uCoherence) [inst : CommRing R] (s : Subring R) :
    @CommRing.toCommSemiring s (Subring.toCommRing s) =
      @SubsemiringClass.toCommSemiring (Subring R) s R
        (@CommRing.toCommSemiring R inst) _ _ := rfl

private theorem nativeLift_private_canonicalSubring_ring_coherence
    (R : Type uCoherence) [inst : CommRing R] (s : Subring R) :
    @CommRing.toRing s (@Subring.toCommRing R inst s) =
      @Subring.toRing R (@CommRing.toRing R inst) s := rfl

def wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift_cachedProposition
  (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [AddCommGroup P'] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P'] : Prop :=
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
    letI weakLiftUpperRing : CommRing A := inferInstance
    letI weakLiftLowerRing : CommRing B := inferInstance
    letI weakLiftOriginalModule : Module A P := inferInstance
    letI weakLiftOriginalModulePrime : Module A P' := inferInstance
    ∀ (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)
      (Q' : Submodule A P') (hIP' : I • (⊤ : Submodule A P') ≤ Q'),
    letI weakLiftHodgeModule : Module A Q := inferInstance
    letI weakLiftHodgeModulePrime : Module A Q' := inferInstance
    letI := originalSubmoduleQuotientModule A P I Q hIP
    letI := originalSubmoduleQuotientModule A P' I Q' hIP'
    ∀ (hproj : Module.Projective (A ⧸ I) (P ⧸ Q))
      (hproj' : Module.Projective (A ⧸ I) (P' ⧸ Q'))
      (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
      (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P')
      (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δA a • F v)
      (hspan : Submodule.span A (Set.range D) = ⊤)
      (hact' : ∀ (a : I) (v : P') (q : Q'), (q:P') = (a:A) • v → D' q = δA a • F' v)
      (hspan' : Submodule.span A (Set.range D') = ⊤),
    let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P Q hIP hproj D F hact hspan
    let ops' := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P' Q' hIP' hproj' D' F' hact' hspan'
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    letI weakLiftNativeModule : Module B (ringHomTensorCarrier A B f P) := inferInstance
    letI weakLiftNativeModulePrime : Module B (ringHomTensorCarrier A B f P') := inferInstance
    letI weakLiftNativeHodgeModule : Module B (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) := inferInstance
    letI weakLiftNativeHodgeModulePrime : Module B (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) := inferInstance
    ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P')
      (gq : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B]
        (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))),
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        (gq q : ringHomTensorCarrier A B f P') = g (q : ringHomTensorCarrier A B f P)) →
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        g (ops.2 q) =
        ops'.2 (gq q)) →
      (∀ v : ringHomTensorCarrier A B f P,
        g (ops.1 v) =
        ops'.1 (g v)) →
      ∃! uv : (P →ₗ[A] P') × (Q →ₗ[A] Q'),
        (∀ q : Q, (uv.2 q : P') = uv.1 (q:P)) ∧
        (∀ q : Q, uv.1 (D q) = D' (uv.2 q)) ∧
        (∀ v : P, uv.1 (F v) = F' (uv.1 v)) ∧
        ringHomTensorMap A B f P P' uv.1 = g ∧
        ∃ hu : ∀ q : Q, uv.1 (q:P) ∈ Q',
          normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' uv.1 hu = gq

-- Mathlib v4.31: the instance-coherence step needs more recursion depth.
set_option maxRecDepth 8000 in
theorem wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift
  (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [AddCommGroup P'] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P'] :
  wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift_cachedProposition p k n hn hp P P' := by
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
    letI weakLiftUpperRing : CommRing A := inferInstance
    letI weakLiftLowerRing : CommRing B := inferInstance
    letI weakLiftOriginalModule : Module A P := inferInstance
    letI weakLiftOriginalModulePrime : Module A P' := inferInstance
    intro Q hIP Q' hIP'
    letI weakLiftHodgeModule : Module A Q := inferInstance
    letI weakLiftHodgeModulePrime : Module A Q' := inferInstance
    letI := originalSubmoduleQuotientModule A P I Q hIP
    letI := originalSubmoduleQuotientModule A P' I Q' hIP'
    intro hproj hproj' D F D' F' hact hspan hact' hspan'
    let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P Q hIP hproj D F hact hspan
    let ops' := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P' Q' hIP' hproj' D' F' hact' hspan'
    have hid := wittFiniteTargetEnlargedOriginal_exists_chosenPair_normalIdentification
      p k n hn hp P Q hIP hproj D F hact hspan
    obtain ⟨r, s, e, hc, U, heD, heF, heq⟩ := hid
    have hid' := wittFiniteTargetEnlargedOriginal_exists_chosenPair_normalIdentification
      p k n hn hp P' Q' hIP' hproj' D' F' hact' hspan'
    obtain ⟨r', s', e', hc', U', heD', heF', heq'⟩ := hid'
    have horiginalLift := wittFiniteTargetOriginal_existsUnique_nativeMorphism_lift
      p k n hn hp (Fin r) (Fin s) (Fin r') (Fin s') P P' Q Q' e e' hc hc' U U'
      D F D' F' heD heF heD' heF'
    letI nativeGroupQ := ringHomTensorAddCommGroup A B f Q
    letI nativeGroupP := ringHomTensorAddCommGroup A B f P
    letI nativeGroupQprime := ringHomTensorAddCommGroup A B f Q'
    letI nativeGroupPprime := ringHomTensorAddCommGroup A B f P'
    letI nativeModuleQ := ringHomTensorTargetModule A B f Q
    letI nativeModuleP := ringHomTensorTargetModule A B f P
    letI nativeModuleQprime := ringHomTensorTargetModule A B f Q'
    letI nativeModulePprime := ringHomTensorTargetModule A B f P'
    letI weakLiftNativeModule : Module B (ringHomTensorCarrier A B f P) := inferInstance
    letI weakLiftNativeModulePrime : Module B (ringHomTensorCarrier A B f P') := inferInstance
    letI weakLiftNativeHodgeModule : Module B (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) := inferInstance
    letI weakLiftNativeHodgeModulePrime : Module B (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) := inferInstance
    let LiftPred := fun
      (z : (ringHomTensorCarrier A B f P →ₛₗ[τ] ringHomTensorCarrier A B f P) ×
        ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f P))
      (zprime : (ringHomTensorCarrier A B f P' →ₛₗ[τ] ringHomTensorCarrier A B f P') ×
        ((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f P')) =>
      ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P')
        (gq : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B]
          (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))),
        (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
          (gq q : ringHomTensorCarrier A B f P') = g (q : ringHomTensorCarrier A B f P)) →
        (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
          g (z.2 q) =
          zprime.2 (gq q)) →
        (∀ v : ringHomTensorCarrier A B f P,
          g (z.1 v) =
          zprime.1 (g v)) →
        ∃! uv : (P →ₗ[A] P') × (Q →ₗ[A] Q'),
          (∀ q : Q, (uv.2 q : P') = uv.1 (q:P)) ∧
          (∀ q : Q, uv.1 (D q) = D' (uv.2 q)) ∧
          (∀ v : P, uv.1 (F v) = F' (uv.1 v)) ∧
          ringHomTensorMap A B f P P' uv.1 = g ∧
          ∃ hu : ∀ q : Q, uv.1 (q:P) ∈ Q',
            normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' uv.1 hu = gq
    have htransport := congrArg₂ LiftPred heq heq'
    refine Eq.mp htransport ?_
    try dsimp only [nativeGroupQ, nativeGroupP, nativeGroupQprime, nativeGroupPprime,
      nativeModuleQ, nativeModuleP, nativeModuleQprime, nativeModulePprime,
      A, B, f, I, J, hIJ, hf, σ, τ, δA, δB, LiftPred] at horiginalLift ⊢
    try simp only [nativeLift_private_canonicalSubring_commSemiring_coherence,
      nativeLift_private_canonicalSubring_ring_coherence, inferInstance] at horiginalLift ⊢
    intro g gq hg hgD hgF
    apply horiginalLift g gq
    · exact hg
    · intro q
      have hq := hgD q
      try dsimp only [weakLiftNativeHodgeModule, weakLiftNativeHodgeModulePrime,
        weakLiftHodgeModule, weakLiftHodgeModulePrime, inferInstance] at hq ⊢
      try simp only [nativeLift_private_canonicalSubring_commSemiring_coherence,
        nativeLift_private_canonicalSubring_ring_coherence, inferInstance] at hq ⊢
      -- Mathlib v4.31: these auxiliary proof names may no longer exist.
      try (delta wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift_cachedProposition._proof_2 wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift_cachedProposition._proof_3 wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift_cachedProposition._proof_5 wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift_cachedProposition._proof_4 at hq)
      try dsimp only [weakLiftOriginalModule, weakLiftOriginalModulePrime,
        weakLiftUpperRing, weakLiftLowerRing, inferInstance] at hq ⊢
      try unfold weakLiftNativeHodgeModule at hq
      try unfold weakLiftNativeHodgeModulePrime at hq
      try unfold weakLiftNativeModule at hq
      try unfold weakLiftNativeModulePrime at hq
      try unfold nativeModuleQ at hq
      try unfold nativeModuleP at hq
      try unfold nativeModuleQprime at hq
      try unfold nativeModulePprime at hq
      try unfold nativeGroupQ at hq
      try unfold nativeGroupP at hq
      try unfold nativeGroupQprime at hq
      try unfold nativeGroupPprime at hq
      try unfold weakLiftHodgeModule at hq
      try unfold weakLiftHodgeModulePrime at hq
      try unfold weakLiftOriginalModule at hq
      try unfold weakLiftOriginalModulePrime at hq
      try unfold weakLiftUpperRing at hq
      try unfold weakLiftLowerRing at hq
      delta inferInstance at hq
      try unfold weakLiftNativeHodgeModule
      try unfold weakLiftNativeHodgeModulePrime
      try unfold weakLiftNativeModule
      try unfold weakLiftNativeModulePrime
      try unfold nativeModuleQ
      try unfold nativeModuleP
      try unfold nativeModuleQprime
      try unfold nativeModulePprime
      try unfold nativeGroupQ
      try unfold nativeGroupP
      try unfold nativeGroupQprime
      try unfold nativeGroupPprime
      try unfold weakLiftHodgeModule
      try unfold weakLiftHodgeModulePrime
      try unfold weakLiftOriginalModule
      try unfold weakLiftOriginalModulePrime
      try unfold weakLiftUpperRing
      try unfold weakLiftLowerRing
      delta inferInstance
      try unfold A at hq
      try unfold A
      try unfold B at hq
      try unfold B
      try unfold f at hq
      try unfold f
      exact hq
    · exact hgF

end VasiuICM
