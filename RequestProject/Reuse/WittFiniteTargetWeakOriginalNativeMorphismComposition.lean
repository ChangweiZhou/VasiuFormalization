import RequestProject.Reuse.NativeTensorMorphismPairComposition
import RequestProject.Reuse.WittFiniteTargetWeakOriginalNativeMorphismLift
import RequestProject.Reuse.NativeTensorMorphismFunctorial
import RequestProject.Reuse.NormalMorphismComposition

-- UNCOMPILED: composition coherence for the unique lifts furnished by M1539.
noncomputable section
namespace VasiuICM
universe uK uP1 uP2 uP3

def wittFiniteTargetWeakOriginal_nativeMorphism_composition_iff_cachedProposition
  (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P1 : Type uP1) (P2 : Type uP2) (P3 : Type uP3)
  [AddCommGroup P1] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P1]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P1] [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P1]
  [AddCommGroup P2] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P2]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P2] [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P2]
  [AddCommGroup P3] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P3]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P3] [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P3] : Prop :=
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δA := wittFiniteTargetEnlargedDivided p k n hn hp
    letI compositionUpperRing : CommRing A := inferInstance
    letI compositionLowerRing : CommRing B := inferInstance
    letI compositionOriginalModule1 : Module A P1 := inferInstance
    letI compositionOriginalModule2 : Module A P2 := inferInstance
    letI compositionOriginalModule3 : Module A P3 := inferInstance
    ∀ (Q1 : Submodule A P1) (hIP1 : I • (⊤ : Submodule A P1) ≤ Q1)
      (Q2 : Submodule A P2) (hIP2 : I • (⊤ : Submodule A P2) ≤ Q2)
      (Q3 : Submodule A P3) (hIP3 : I • (⊤ : Submodule A P3) ≤ Q3),
    letI := originalSubmoduleQuotientModule A P1 I Q1 hIP1
    letI := originalSubmoduleQuotientModule A P2 I Q2 hIP2
    letI := originalSubmoduleQuotientModule A P3 I Q3 hIP3
    ∀ (hproj1 : Module.Projective (A ⧸ I) (P1 ⧸ Q1))
      (D1 : Q1 →ₛₗ[σ] P1) (F1 : P1 →ₛₗ[σ] P1)
      (hact1 : ∀ (a : I) (v : P1) (q : Q1), (q:P1) = (a:A) • v → D1 q = δA a • F1 v)
      (hspan1 : Submodule.span A (Set.range D1) = ⊤)
      (hproj2 : Module.Projective (A ⧸ I) (P2 ⧸ Q2))
      (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
      (hact2 : ∀ (a : I) (v : P2) (q : Q2), (q:P2) = (a:A) • v → D2 q = δA a • F2 v)
      (hspan2 : Submodule.span A (Set.range D2) = ⊤)
      (hproj3 : Module.Projective (A ⧸ I) (P3 ⧸ Q3))
      (D3 : Q3 →ₛₗ[σ] P3) (F3 : P3 →ₛₗ[σ] P3)
      (hact3 : ∀ (a : I) (v : P3) (q : Q3), (q:P3) = (a:A) • v → D3 q = δA a • F3 v)
      (hspan3 : Submodule.span A (Set.range D3) = ⊤),
    let ops1 := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P1 Q1 hIP1 hproj1 D1 F1 hact1 hspan1
    let ops2 := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P2 Q2 hIP2 hproj2 D2 F2 hact2 hspan2
    let ops3 := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P3 Q3 hIP3 hproj3 D3 F3 hact3 hspan3
    letI := ringHomTensorAddCommGroup A B f Q1
    letI := ringHomTensorAddCommGroup A B f P1
    letI := ringHomTensorAddCommGroup A B f Q2
    letI := ringHomTensorAddCommGroup A B f P2
    letI := ringHomTensorAddCommGroup A B f Q3
    letI := ringHomTensorAddCommGroup A B f P3
    letI := ringHomTensorTargetModule A B f Q1
    letI := ringHomTensorTargetModule A B f P1
    letI := ringHomTensorTargetModule A B f Q2
    letI := ringHomTensorTargetModule A B f P2
    letI := ringHomTensorTargetModule A B f Q3
    letI := ringHomTensorTargetModule A B f P3
    ∀ (g12 : ringHomTensorCarrier A B f P1 →ₗ[B] ringHomTensorCarrier A B f P2)
      (g23 : ringHomTensorCarrier A B f P2 →ₗ[B] ringHomTensorCarrier A B f P3)
      (gq12 : (LinearMap.range (ringHomTensorMap A B f Q1 P1 Q1.subtype)) →ₗ[B] (LinearMap.range (ringHomTensorMap A B f Q2 P2 Q2.subtype)))
      (gq23 : (LinearMap.range (ringHomTensorMap A B f Q2 P2 Q2.subtype)) →ₗ[B] (LinearMap.range (ringHomTensorMap A B f Q3 P3 Q3.subtype))),
      (∀ q : (LinearMap.range (ringHomTensorMap A B f Q1 P1 Q1.subtype)), (gq12 q : ringHomTensorCarrier A B f P2) = g12 (q : ringHomTensorCarrier A B f P1)) →
      (∀ q : (LinearMap.range (ringHomTensorMap A B f Q1 P1 Q1.subtype)), g12 (ops1.2 q) = ops2.2 (gq12 q)) →
      (∀ v : ringHomTensorCarrier A B f P1, g12 (ops1.1 v) = ops2.1 (g12 v)) →
      (∀ q : (LinearMap.range (ringHomTensorMap A B f Q2 P2 Q2.subtype)), (gq23 q : ringHomTensorCarrier A B f P3) = g23 (q : ringHomTensorCarrier A B f P2)) →
      (∀ q : (LinearMap.range (ringHomTensorMap A B f Q2 P2 Q2.subtype)), g23 (ops2.2 q) = ops3.2 (gq23 q)) →
      (∀ v : ringHomTensorCarrier A B f P2, g23 (ops2.1 v) = ops3.1 (g23 v)) →
    let Lift12 := fun uv : (P1 →ₗ[A] P2) × (Q1 →ₗ[A] Q2) =>
      (∀ q : Q1, (uv.2 q : P2) = uv.1 (q:P1)) ∧
      (∀ q : Q1, uv.1 (D1 q) = D2 (uv.2 q)) ∧
      (∀ v : P1, uv.1 (F1 v) = F2 (uv.1 v)) ∧
      ringHomTensorMap A B f P1 P2 uv.1 = g12 ∧
      ∃ hu : ∀ q : Q1, uv.1 (q:P1) ∈ Q2,
        normalOriginalSourceTensorHodgeMorphism A B f P1 P2 Q1 Q2 uv.1 hu = gq12
    let Lift23 := fun uv : (P2 →ₗ[A] P3) × (Q2 →ₗ[A] Q3) =>
      (∀ q : Q2, (uv.2 q : P3) = uv.1 (q:P2)) ∧
      (∀ q : Q2, uv.1 (D2 q) = D3 (uv.2 q)) ∧
      (∀ v : P2, uv.1 (F2 v) = F3 (uv.1 v)) ∧
      ringHomTensorMap A B f P2 P3 uv.1 = g23 ∧
      ∃ hu : ∀ q : Q2, uv.1 (q:P2) ∈ Q3,
        normalOriginalSourceTensorHodgeMorphism A B f P2 P3 Q2 Q3 uv.1 hu = gq23
    let Lift13 := fun uv : (P1 →ₗ[A] P3) × (Q1 →ₗ[A] Q3) =>
      (∀ q : Q1, (uv.2 q : P3) = uv.1 (q:P1)) ∧
      (∀ q : Q1, uv.1 (D1 q) = D3 (uv.2 q)) ∧
      (∀ v : P1, uv.1 (F1 v) = F3 (uv.1 v)) ∧
      ringHomTensorMap A B f P1 P3 uv.1 = g23.comp g12 ∧
      ∃ hu : ∀ q : Q1, uv.1 (q:P1) ∈ Q3,
        normalOriginalSourceTensorHodgeMorphism A B f P1 P3 Q1 Q3 uv.1 hu = gq23.comp gq12
    ∀ (uv12 : (P1 →ₗ[A] P2) × (Q1 →ₗ[A] Q2))
      (uv23 : (P2 →ₗ[A] P3) × (Q2 →ₗ[A] Q3)),
      Lift12 uv12 → Lift23 uv23 →
      ∀ uv13 : (P1 →ₗ[A] P3) × (Q1 →ₗ[A] Q3),
        Lift13 uv13 ↔ uv13 = (uv23.1.comp uv12.1, uv23.2.comp uv12.2)

theorem wittFiniteTargetWeakOriginal_nativeMorphism_composition_iff
  (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P1 : Type uP1) (P2 : Type uP2) (P3 : Type uP3)
  [AddCommGroup P1] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P1]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P1] [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P1]
  [AddCommGroup P2] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P2]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P2] [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P2]
  [AddCommGroup P3] [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P3]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P3] [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P3] :
  wittFiniteTargetWeakOriginal_nativeMorphism_composition_iff_cachedProposition p k n hn hp P1 P2 P3 := by
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δA := wittFiniteTargetEnlargedDivided p k n hn hp
    letI compositionUpperRing : CommRing A := inferInstance
    letI compositionLowerRing : CommRing B := inferInstance
    letI compositionOriginalModule1 : Module A P1 := inferInstance
    letI compositionOriginalModule2 : Module A P2 := inferInstance
    letI compositionOriginalModule3 : Module A P3 := inferInstance
    intro Q1 hIP1 Q2 hIP2 Q3 hIP3
    letI := originalSubmoduleQuotientModule A P1 I Q1 hIP1
    letI := originalSubmoduleQuotientModule A P2 I Q2 hIP2
    letI := originalSubmoduleQuotientModule A P3 I Q3 hIP3
    intro hproj1 D1 F1 hact1 hspan1 hproj2 D2 F2 hact2 hspan2 hproj3 D3 F3 hact3 hspan3
    let ops1 := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P1 Q1 hIP1 hproj1 D1 F1 hact1 hspan1
    let ops2 := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P2 Q2 hIP2 hproj2 D2 F2 hact2 hspan2
    let ops3 := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P3 Q3 hIP3 hproj3 D3 F3 hact3 hspan3
    let τ := wittFiniteTargetFrobenius p k n hn
    have hlift13 := wittFiniteTargetWeakOriginal_existsUnique_nativeMorphism_lift
      p k n hn hp P1 P3 Q1 hIP1 Q3 hIP3 hproj1 hproj3
      D1 F1 D3 F3 hact1 hspan1 hact3 hspan3
    have hcompositionPartial := nativeTensorMorphismPair_composition_iff_of_unique_lift
      A B f P1 P2 P3 Q1 Q2 Q3 σ τ D1 F1 D2 F2 D3 F3
      ops1 ops2 ops3
    try unfold ops1 at hcompositionPartial
    try unfold ops1
    try unfold ops2 at hcompositionPartial
    try unfold ops2
    try unfold ops3 at hcompositionPartial
    try unfold ops3
    try unfold compositionOriginalModule1 at hcompositionPartial
    try unfold compositionOriginalModule1
    try unfold compositionOriginalModule2 at hcompositionPartial
    try unfold compositionOriginalModule2
    try unfold compositionOriginalModule3 at hcompositionPartial
    try unfold compositionOriginalModule3
    try unfold compositionUpperRing at hcompositionPartial
    try unfold compositionUpperRing
    try unfold compositionLowerRing at hcompositionPartial
    try unfold compositionLowerRing
    try unfold σ at hcompositionPartial
    try unfold σ
    try unfold τ at hcompositionPartial
    try unfold τ
    try unfold f at hcompositionPartial
    try unfold f
    try unfold A at hcompositionPartial
    try unfold A
    try unfold B at hcompositionPartial
    try unfold B
    try delta inferInstance at hcompositionPartial
    try delta inferInstance
    apply hcompositionPartial
    try unfold ops1 at hlift13
    try unfold ops1
    try unfold ops3 at hlift13
    try unfold ops3
    try unfold compositionOriginalModule1 at hlift13
    try unfold compositionOriginalModule1
    try unfold compositionOriginalModule2 at hlift13
    try unfold compositionOriginalModule2
    try unfold compositionOriginalModule3 at hlift13
    try unfold compositionOriginalModule3
    try unfold compositionUpperRing at hlift13
    try unfold compositionUpperRing
    try unfold compositionLowerRing at hlift13
    try unfold compositionLowerRing
    try unfold σ at hlift13
    try unfold σ
    try unfold τ at hlift13
    try unfold τ
    try unfold f at hlift13
    try unfold f
    try unfold A at hlift13
    try unfold A
    try unfold B at hlift13
    try unfold B
    try delta inferInstance at hlift13
    try delta inferInstance
    exact hlift13

end VasiuICM
