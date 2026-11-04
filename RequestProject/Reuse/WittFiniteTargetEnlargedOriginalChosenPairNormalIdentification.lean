import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalNormalOperators
import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorChosenPair
import RequestProject.Reuse.NormalOriginalSourceTensorOperators
import RequestProject.Reuse.WittFiniteTargetEnlargedStepDivided
import RequestProject.Reuse.WittFiniteTargetEnlargedKernel
import RequestProject.Reuse.WittFiniteTargetStepReadbacks

noncomputable section
namespace VasiuICM
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedOriginal_exists_chosenPair_normalIdentification"

universe uK uP

theorem wittFiniteTargetEnlargedOriginal_exists_chosenPair_normalIdentification :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q),
    letI := originalSubmoduleQuotientModule A P I Q hIP
    ∀ (hproj : Module.Projective (A ⧸ I) (P ⧸ Q)),
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    ∀ (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v),
    ∀ (hD : Submodule.span A (Set.range D) = ⊤),
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
        e (idealNormalSubmoduleDivided A I σ δ (Fin r) (Fin s) U q) =
          D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v : (Fin r → A) × (Fin s → A),
        e (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (e v)) ∧
      let B := wittFiniteTargetRestrictedSubring p k n hn
      let f := wittFiniteTargetStepMap p k n hn
      let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
      let τ := wittFiniteTargetFrobenius p k n hn
      let δB := wittFiniteTargetDividedFrobenius p k n hn hp
      let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
      let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
      letI := ringHomTensorAddCommGroup A B f Q
      letI := ringHomTensorAddCommGroup A B f P
      letI := ringHomTensorTargetModule A B f Q
      letI := ringHomTensorTargetModule A B f P
      (normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U,
        normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U) =
      wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P Q hIP hproj D F hact hD :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P] => by
    intro A I σ δ Q hIP
    letI := originalSubmoduleQuotientModule A P I Q hIP
    intro hproj D F hact hD
    have hnormal := wittFiniteTargetEnlargedOriginal_exists_normalOperators
      p k n hn hp P Q hIP hproj D F hact hD
    obtain ⟨r,s,e,hc,U,heD,heF⟩ := hnormal
    refine ⟨r,s,e,hc,U,heD,heF,?_⟩
    intro B f J τ δB hIJ hf
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    have hFread : ∀ v : P,
        normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
          (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v) := by
      intro v
      exact normalOriginalSourceTensorFrobenius_tmul_one (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) v
    have hDread : ∀ q : Q,
        normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U
          (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        ringHomTensorTmul A B f P 1 (D q) := by
      intro q
      exact normalOriginalSourceTensorDivided_generator (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) q
    have hspec := wittFiniteTargetEnlargedOriginal_tensorOperatorPair_spec
      p k n hn hp P Q hIP hproj D F hact hD
    apply Prod.ext
    · apply ringHomTensorSemilinear_ext_tmul_one
        A B f P (ringHomTensorCarrier A B f P) τ
      intro v
      exact (hFread v).trans (hspec.1 v).symm
    · apply normalOriginalSourceTensorHodgeSemilinear_ext_generator
        A B f P (ringHomTensorCarrier A B f P) τ Q
      intro q
      exact (hDread q).trans (hspec.2 q).symm

end VasiuICM
