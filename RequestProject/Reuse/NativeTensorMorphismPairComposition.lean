import RequestProject.Reuse.NativeTensorMorphismFunctorial
import RequestProject.Reuse.NormalMorphismComposition

-- UNCOMPILED generic presentation split. Actual unique lifting is an explicit premise.
noncomputable section
namespace VasiuICM
universe uA uB uP1 uP2 uP3

theorem nativeTensorMorphismPair_composition_iff_of_unique_lift :
  ∀ (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
    (P1 : Type uP1) (P2 : Type uP2) (P3 : Type uP3)
    [AddCommGroup P1] [Module A P1] [AddCommGroup P2] [Module A P2]
    [AddCommGroup P3] [Module A P3]
    (Q1 : Submodule A P1) (Q2 : Submodule A P2) (Q3 : Submodule A P3)
    (σ : A →+* A) (τ : B →+* B)
    (D1 : Q1 →ₛₗ[σ] P1) (F1 : P1 →ₛₗ[σ] P1)
    (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
    (D3 : Q3 →ₛₗ[σ] P3) (F3 : P3 →ₛₗ[σ] P3),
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
    ∀ (ops1 : (ringHomTensorCarrier A B f P1 →ₛₗ[τ] ringHomTensorCarrier A B f P1) ×
        ((LinearMap.range (ringHomTensorMap A B f Q1 P1 Q1.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f P1))
      (ops2 : (ringHomTensorCarrier A B f P2 →ₛₗ[τ] ringHomTensorCarrier A B f P2) ×
        ((LinearMap.range (ringHomTensorMap A B f Q2 P2 Q2.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f P2))
      (ops3 : (ringHomTensorCarrier A B f P3 →ₛₗ[τ] ringHomTensorCarrier A B f P3) ×
        ((LinearMap.range (ringHomTensorMap A B f Q3 P3 Q3.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f P3))
      (hlift13 : ∀ (g13 : ringHomTensorCarrier A B f P1 →ₗ[B] ringHomTensorCarrier A B f P3)
        (gq13 : (LinearMap.range (ringHomTensorMap A B f Q1 P1 Q1.subtype)) →ₗ[B] (LinearMap.range (ringHomTensorMap A B f Q3 P3 Q3.subtype))),
        (∀ q : (LinearMap.range (ringHomTensorMap A B f Q1 P1 Q1.subtype)), (gq13 q : ringHomTensorCarrier A B f P3) = g13 (q : ringHomTensorCarrier A B f P1)) →
        (∀ q : (LinearMap.range (ringHomTensorMap A B f Q1 P1 Q1.subtype)), g13 (ops1.2 q) = ops3.2 (gq13 q)) →
        (∀ v : ringHomTensorCarrier A B f P1, g13 (ops1.1 v) = ops3.1 (g13 v)) →
        ∃! uv : (P1 →ₗ[A] P3) × (Q1 →ₗ[A] Q3),
          (∀ q : Q1, (uv.2 q : P3) = uv.1 (q:P1)) ∧
          (∀ q : Q1, uv.1 (D1 q) = D3 (uv.2 q)) ∧
          (∀ v : P1, uv.1 (F1 v) = F3 (uv.1 v)) ∧
          ringHomTensorMap A B f P1 P3 uv.1 = g13 ∧
          ∃ hu : ∀ q : Q1, uv.1 (q:P1) ∈ Q3,
            normalOriginalSourceTensorHodgeMorphism A B f P1 P3 Q1 Q3 uv.1 hu = gq13),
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
        Lift13 uv13 ↔ uv13 = (uv23.1.comp uv12.1, uv23.2.comp uv12.2) :=
  fun (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
    (P1 : Type uP1) (P2 : Type uP2) (P3 : Type uP3)
    [AddCommGroup P1] [Module A P1] [AddCommGroup P2] [Module A P2]
    [AddCommGroup P3] [Module A P3]
    (Q1 : Submodule A P1) (Q2 : Submodule A P2) (Q3 : Submodule A P3)
    (σ : A →+* A) (τ : B →+* B)
    (D1 : Q1 →ₛₗ[σ] P1) (F1 : P1 →ₛₗ[σ] P1)
    (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
    (D3 : Q3 →ₛₗ[σ] P3) (F3 : P3 →ₛₗ[σ] P3) => by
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
    intro ops1 ops2 ops3 hlift13
    intro g12 g23 gq12 gq23 hc12 hD12 hF12 hc23 hD23 hF23
    have hex := hlift13 (g23.comp g12) (gq23.comp gq12)
      (by
        intro q
        exact (hc23 (gq12 q)).trans (congrArg g23 (hc12 q)))
      (by
        intro q
        exact (congrArg g23 (hD12 q)).trans (hD23 (gq12 q)))
      (by
        intro v
        exact (congrArg g23 (hF12 v)).trans (hF23 (g12 v)))
    obtain ⟨w, hw, huniq⟩ := hex
    intro Lift12 Lift23 Lift13 uv12 uv23 huv12 huv23 uv13
    rcases huv12 with ⟨ho12, hd12, hf12, ht12, hu12, hq12⟩
    rcases huv23 with ⟨ho23, hd23, hf23, ht23, hu23, hq23⟩
    have hcomp : Lift13 (uv23.1.comp uv12.1, uv23.2.comp uv12.2) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact normalMorphism_comp_coe A P1 P2 P3 Q1 Q2 Q3
          uv12.1 uv23.1 uv12.2 uv23.2 ho12 ho23
      · intro q
        exact (congrArg uv23.1 (hd12 q)).trans (hd23 (uv12.2 q))
      · intro v
        exact (congrArg uv23.1 (hf12 v)).trans (hf23 (uv12.1 v))
      · exact (ringHomTensorMap_comp A B f P1 P2 P3 uv12.1 uv23.1).trans
          (congrArg₂ (fun h g => h.comp g) ht23 ht12)
      · refine ⟨(fun q => hu23 ⟨uv12.1 (q:P1), hu12 q⟩), ?_⟩
        exact (normalOriginalSourceTensorHodgeMorphism_comp A B f P1 P2 P3
          Q1 Q2 Q3 uv12.1 uv23.1 hu12 hu23).trans
          (congrArg₂ (fun h g => h.comp g) hq23 hq12)
    constructor
    · intro huv13
      exact (huniq uv13 huv13).trans
        (huniq (uv23.1.comp uv12.1, uv23.2.comp uv12.2) hcomp).symm
    · intro huv13
      subst uv13
      exact hcomp

end VasiuICM
