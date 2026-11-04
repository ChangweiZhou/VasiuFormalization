import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorChosenPair
import RequestProject.Reuse.NativeTensorOperatorPairComparison

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedOriginal_chosenPair_comparison"

noncomputable section
namespace VasiuICM
universe uK uX uY

theorem wittFiniteTargetEnlargedOriginal_chosenPair_comparison :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (X : Type uX) [AddCommGroup X]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) X]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) X]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) X],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ (QX : Submodule A X) (hIP : I • (⊤ : Submodule A X) ≤ QX),
    letI := originalSubmoduleQuotientModule A X I QX hIP
    ∀ (hproj : Module.Projective (A ⧸ I) (X ⧸ QX)),
    ∀ (DX : QX →ₛₗ[σ] X) (FX : X →ₛₗ[σ] X),
    ∀ (hact : ∀ (a : I) (v : X) (q : QX), (q:X) = (a:A) • v → DX q = δ a • FX v),
    ∀ (hD : Submodule.span A (Set.range DX) = ⊤),
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let τ := wittFiniteTargetFrobenius p k n hn
    letI := ringHomTensorAddCommGroup A B f QX
    letI := ringHomTensorAddCommGroup A B f X
    letI := ringHomTensorTargetModule A B f QX
    letI := ringHomTensorTargetModule A B f X
    ∀ (Y : Type uY) [AddCommGroup Y] [Module B Y]
      (QY : Submodule B Y) (FY : Y →ₛₗ[τ] Y) (DY : QY →ₛₗ[τ] Y)
      (R : X →ₛₗ[f] Y) (RQ : QX →ₛₗ[f] QY),
    (∀ x : X, R (FX x) = FY (R x)) →
    (∀ q : QX, R (DX q) = DY (RQ q)) →
    ∀ (E : ringHomTensorCarrier A B f X ≃ₗ[B] Y) (EQ : (LinearMap.range (ringHomTensorMap A B f QX X QX.subtype)) ≃ₗ[B] QY),
    (∀ x : X, E (ringHomTensorTmul A B f X 1 x) = R x) →
    (∀ q : QX, EQ (normalOriginalSourceTensorHodgeGenerator A B f X QX q) = RQ q) →
    let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp X QX hIP hproj DX FX hact hD;
    E.toLinearMap.comp ops.1 = FY.comp E.toLinearMap ∧
    E.toLinearMap.comp ops.2 = DY.comp EQ.toLinearMap :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (X : Type uX) [AddCommGroup X]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) X]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) X]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) X] => by
    intro A I σ δ QX hIP
    letI := originalSubmoduleQuotientModule A X I QX hIP
    intro hproj DX FX hact hD
    intro B f τ
    letI := ringHomTensorAddCommGroup A B f QX
    letI := ringHomTensorAddCommGroup A B f X
    letI := ringHomTensorTargetModule A B f QX
    letI := ringHomTensorTargetModule A B f X
    intro Y _ _ QY FY DY R RQ hRF hRD E EQ hE hEQ ops
    apply nativeTensorOperatorPair_comparison_of_readbacks
      A B f X Y QX QY σ τ FX DX FY DY R RQ hRF hRD E EQ hE hEQ ops
    exact wittFiniteTargetEnlargedOriginal_tensorOperatorPair_spec
      p k n hn hp X QX hIP hproj DX FX hact hD

end VasiuICM
