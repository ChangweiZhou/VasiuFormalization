import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorOperatorLaws
import RequestProject.Reuse.NormalOriginalSourceTensorFiniteFree
import RequestProject.Reuse.NormalOriginalSourceTensorQuotientFiniteFree
import Mathlib.Algebra.Module.Projective

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedOriginal_exists_tensorWindowCertificates"

noncomputable section
namespace VasiuICM
universe uK uP

theorem wittFiniteTargetEnlargedOriginal_exists_tensorWindowCertificates :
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
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v) →
    Submodule.span A (Set.range D) = ⊤ →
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
      (∀ v : P, normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
        (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ q : Q, normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U
        (normalOriginalSourceTensorHodgeGenerator A B f P Q q) = ringHomTensorTmul A B f P 1 (D q)) ∧
      (∀ (b : B) (v : P), normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U
        (ringHomTensorTmul A B f P b v) = τ b • ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ (b : B) (q : Q), normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U
        (b • normalOriginalSourceTensorHodgeGenerator A B f P Q q) = τ b • ringHomTensorTmul A B f P 1 (D q)) ∧
      (J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)) ≤ LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) ∧
      (∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)),
        (q : ringHomTensorCarrier A B f P) = (a : B) • v →
        normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U q = δB a • normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U v) ∧
      Submodule.span B (Set.range (normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U)) = ⊤ ∧
      Module.Finite B (ringHomTensorCarrier A B f P) ∧
      Module.Free B (ringHomTensorCarrier A B f P) ∧
      Module.Projective B (ringHomTensorCarrier A B f P) ∧
      letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
        (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J (Fin r) (Fin s) P Q e hc hIJ hf)
      Module.Finite (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ∧
      Module.Free (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ∧
      Module.Projective (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) :=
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
    have hPB := normalOriginalSourceTensor_finite_free A B f (Fin r) (Fin s) P e
    letI : Module.Free B (ringHomTensorCarrier A B f P) := hPB.2
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro v
      exact normalOriginalSourceTensorFrobenius_tmul_one (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) v
    · intro q
      exact normalOriginalSourceTensorDivided_generator (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) q
    · intro b v
      exact normalOriginalSourceTensorFrobenius_tmul (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) b v
    · intro b q
      apply semilinear_map_smul_eq_of_eq
      exact normalOriginalSourceTensorDivided_generator (A := A) (B := B) (f := f) (I := I) (J := J)
        (l := Fin r) (t := Fin s) (P := P) (Q := Q) (e := e) (hQ := hc)
        (hIJ := hIJ) (hf := hf) (τ := τ) (δB := δB) (θB := (p:B)) (U := U)
        (σ := σ) (δA := δ) (θA := (p:A))
        (iMap := wittFiniteTargetEnlargedStepMap p k n hn hp)
        (hi := wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (hσ := wittFiniteTargetStepMap_frobenius p k n hn)
        (hδ := wittFiniteTargetEnlargedStepMap_divided p k n hn hp)
        (hθ := map_natCast f p) (D := D) (F := F) (heD := heD) (heF := heF) q

    · exact normalOriginalSourceTensorHodge_ideal_smul_le
        A B f I J (Fin r) (Fin s) P Q e hc hIJ hf
    · exact normalOriginalSourceTensorOperators_ideal_action
        A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB (p:B) U
        (wittFiniteTargetDividedFrobenius_relation p k n hn hp)
    · exact normalOriginalSourceTensorDivided_span
        A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U
        (wittFiniteTargetVOne p k n hn hp)
        (wittFiniteTargetDividedFrobenius_VOne p k n hn hp)
    · exact hPB.1
    · exact hPB.2
    · infer_instance
    ·
      letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
        (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J (Fin r) (Fin s) P Q e hc hIJ hf)
      have hquot := normalOriginalSourceTensorQuotient_finite_free A B f I J (Fin r) (Fin s) P Q e hc hIJ hf
      letI : Module.Free (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) := hquot.2
      exact ⟨hquot.1,hquot.2,inferInstance⟩

end VasiuICM
