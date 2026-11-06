import RequestProject.Reuse.WittFiniteTargetWeakOriginalNativeMorphismLift
import RequestProject.Reuse.NativeTensorMorphismFunctorial

-- UNCOMPILED: M1539 supplies unique lifting; no chosen lift is defined here.
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetWeakOriginal_nativeMorphism_identity_iff"

noncomputable section
namespace VasiuICM
universe uK uP

/-- The unique original lift of the native identity is the original identity pair. -/
theorem wittFiniteTargetWeakOriginal_nativeMorphism_identity_iff :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP)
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
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
    (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
    (P : Type uP)
    [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
    [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
    [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P] => by
    intro A B f I σ δA Q hIP
    letI := originalSubmoduleQuotientModule A P I Q hIP
    intro hproj D F hact hspan ops
    have hlift := wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift
      p k n hn hp P P Q hIP Q hIP hproj hproj D F D F hact hspan hact hspan
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    have hex := hlift
      (LinearMap.id : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P)
      (LinearMap.id : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B]
        (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)))
      (fun q => rfl) (fun q => rfl) (fun v => rfl)
    obtain ⟨w, hw, huniq⟩ := hex
    intro IsIdentityLift uv
    have hid : IsIdentityLift (LinearMap.id, LinearMap.id) := by
      refine ⟨(fun q => rfl), (fun q => rfl), (fun v => rfl), ?_, ?_⟩
      · exact ringHomTensorMap_id A B f P
      · exact ⟨(fun q => q.property), normalOriginalSourceTensorHodgeMorphism_id A B f P Q⟩
    constructor
    · intro huv
      exact (huniq uv huv).trans (huniq (LinearMap.id, LinearMap.id) hid).symm
    · intro huv
      subst uv
      exact hid

end VasiuICM
