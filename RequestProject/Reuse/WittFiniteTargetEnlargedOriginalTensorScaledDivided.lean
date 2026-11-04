import RequestProject.Reuse.SemilinearMapSmulFromEq
import RequestProject.Reuse.NormalOriginalSourceTensorOperators
import RequestProject.Reuse.WittFiniteTargetEnlargedStepDivided
import RequestProject.Reuse.WittFiniteTargetEnlargedKernel
import RequestProject.Reuse.WittFiniteTargetStepReadbacks

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedOriginalTensor_scaled_divided_of_pure"

noncomputable section
namespace VasiuICM
universe uK uP

/-- Actual fixed-witness native tensor readback; all frame aliases are theorem-bound lets. -/
theorem wittFiniteTargetEnlargedOriginalTensor_scaled_divided_of_pure :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let δA := wittFiniteTargetEnlargedDivided p k n hn hp
    let δB := wittFiniteTargetDividedFrobenius p k n hn hp
    ∀ (Q : Submodule A P) (r s : ℕ)
    (e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P)
    (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)))
    (U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)))
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (heD : ∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      e (idealNormalSubmoduleDivided A I σ δA (Fin r) (Fin s) U q) =
        D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q))
    (heF : ∀ v : (Fin r → A) × (Fin s → A),
      e (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (e v)),
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ q : Q,
    normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
      ringHomTensorTmul A B f P 1 (D q) →
    ∀ b : B, normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U (b • normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
      τ b • ringHomTensorTmul A B f P 1 (D q) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P] => by
    intro A B f I J σ τ δA δB Q r s e hc U D F heD heF
    intro hIJ hf
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    intro q hpure b
    apply semilinear_map_smul_eq_of_eq
    exact hpure

end VasiuICM
