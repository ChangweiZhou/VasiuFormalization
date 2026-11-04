import RequestProject.Reuse.NormalOriginalSourceTensorOperators
import RequestProject.Reuse.WittFiniteTargetEnlargedStepDivided
import RequestProject.Reuse.WittFiniteTargetEnlargedKernel
import RequestProject.Reuse.WittFiniteTargetStepReadbacks

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedOriginalTensor_frobenius_readbacks"

noncomputable section
namespace VasiuICM
universe uK uP

/-- Actual fixed-witness native tensor readback; all frame aliases are theorem-bound lets. -/
theorem wittFiniteTargetEnlargedOriginalTensor_frobenius_readbacks :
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
    (∀ v : P, normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
      (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
    (∀ (b : B) (v : P), normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
      (ringHomTensorTmul A B f P b v) = τ b • ringHomTensorTmul A B f P 1 (F v)) :=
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
    constructor
    · intro v
      exact normalOriginalSourceTensorFrobenius_tmul_one (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δA) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) v
    · intro b v
      exact normalOriginalSourceTensorFrobenius_tmul (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δA) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) b v

end VasiuICM
