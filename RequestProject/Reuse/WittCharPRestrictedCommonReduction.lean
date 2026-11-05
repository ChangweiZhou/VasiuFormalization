import RequestProject.Reuse.TensorSurjectiveReductionKernel
import RequestProject.Reuse.TensorResidueTargetEquiv
import RequestProject.Reuse.WittCharPOriginalTangentModule
import RequestProject.Reuse.RingHomScalarExtensionData
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uK uB uL uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)

def wittCharPRestrictedCommonReduction :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP;
  (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P) →ₛₗ[(wittCharPRestrictedConstantCoeff p B l ρB hB M hM)] (B ⊗[A] (P ⧸ Q)) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP
  letI := (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρA hA N hN).toAlgebra
  letI := (f.comp (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)).toAlgebra
  letI : IsScalarTower (wittCharPRestrictedSubring p A k ρA hA N hN) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := wittCharPOriginalTangentTower p A k ρA hA N hN P Q hIP
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρA hA N hN) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρA hA N hN) A (wittCharPRestrictedConstantCoeff_surjective p A k ρA hA N hN)
  let c : (wittCharPRestrictedSubring p B l ρB hB M hM) →ₐ[(wittCharPRestrictedSubring p A k ρA hA N hN)] B := { (wittCharPRestrictedConstantCoeff p B l ρB hB M hM) with commutes' := fun _ => rfl }
  let E := tensorResidueTargetEquiv (wittCharPRestrictedSubring p A k ρA hA N hN) A B (P ⧸ Q)

  exact E.toLinearMap.comp (tensorSurjectiveReduction (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) B c P (P ⧸ Q) Q.mkQ)

theorem wittCharPRestrictedCommonReduction_tmul :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP;
  ∀ (b : (wittCharPRestrictedSubring p B l ρB hB M hM)) (x : P), wittCharPRestrictedCommonReduction p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P b x) = (wittCharPRestrictedConstantCoeff p B l ρB hB M hM) b ⊗ₜ[A] Q.mkQ x := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP
  letI := (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρA hA N hN).toAlgebra
  letI := (f.comp (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)).toAlgebra
  letI : IsScalarTower (wittCharPRestrictedSubring p A k ρA hA N hN) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := wittCharPOriginalTangentTower p A k ρA hA N hN P Q hIP
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρA hA N hN) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρA hA N hN) A (wittCharPRestrictedConstantCoeff_surjective p A k ρA hA N hN)
  let c : (wittCharPRestrictedSubring p B l ρB hB M hM) →ₐ[(wittCharPRestrictedSubring p A k ρA hA N hN)] B := { (wittCharPRestrictedConstantCoeff p B l ρB hB M hM) with commutes' := fun _ => rfl }
  let E := tensorResidueTargetEquiv (wittCharPRestrictedSubring p A k ρA hA N hN) A B (P ⧸ Q)

  intro b x
  exact tensorResidueTargetEquiv_tmul (wittCharPRestrictedSubring p A k ρA hA N hN) A B (P ⧸ Q) ((wittCharPRestrictedConstantCoeff p B l ρB hB M hM) b) (Q.mkQ x)

theorem wittCharPRestrictedCommonReduction_surjective :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP;
  Function.Surjective (wittCharPRestrictedCommonReduction p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP
  letI := (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρA hA N hN).toAlgebra
  letI := (f.comp (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)).toAlgebra
  letI : IsScalarTower (wittCharPRestrictedSubring p A k ρA hA N hN) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := wittCharPOriginalTangentTower p A k ρA hA N hN P Q hIP
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρA hA N hN) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρA hA N hN) A (wittCharPRestrictedConstantCoeff_surjective p A k ρA hA N hN)
  let c : (wittCharPRestrictedSubring p B l ρB hB M hM) →ₐ[(wittCharPRestrictedSubring p A k ρA hA N hN)] B := { (wittCharPRestrictedConstantCoeff p B l ρB hB M hM) with commutes' := fun _ => rfl }
  let E := tensorResidueTargetEquiv (wittCharPRestrictedSubring p A k ρA hA N hN) A B (P ⧸ Q)

  exact E.surjective.comp (tensorSurjectiveReduction_surjective (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) B c P (P ⧸ Q) Q.mkQ (wittCharPRestrictedConstantCoeff_surjective p B l ρB hB M hM) Q.mkQ_surjective)

theorem wittCharPRestrictedCommonReduction_kernel :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP;
  (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) = LinearMap.ker (wittCharPRestrictedCommonReduction p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρA hA N hN P Q hIP
  letI := (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρA hA N hN).toAlgebra
  letI := (f.comp (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)).toAlgebra
  letI : IsScalarTower (wittCharPRestrictedSubring p A k ρA hA N hN) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := wittCharPOriginalTangentTower p A k ρA hA N hN P Q hIP
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρA hA N hN) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρA hA N hN) A (wittCharPRestrictedConstantCoeff_surjective p A k ρA hA N hN)
  let c : (wittCharPRestrictedSubring p B l ρB hB M hM) →ₐ[(wittCharPRestrictedSubring p A k ρA hA N hN)] B := { (wittCharPRestrictedConstantCoeff p B l ρB hB M hM) with commutes' := fun _ => rfl }
  let E := tensorResidueTargetEquiv (wittCharPRestrictedSubring p A k ρA hA N hN) A B (P ⧸ Q)

  have hk := tensorSurjectiveReduction_kernel (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) B c P (P ⧸ Q) Q.mkQ (wittCharPRestrictedConstantCoeff_surjective p B l ρB hB M hM) Q.mkQ_surjective Q (Submodule.ker_mkQ Q).symm
  ext z
  change z ∈ (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) ↔ E ((tensorSurjectiveReduction (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) B c P (P ⧸ Q) Q.mkQ) z) = 0
  rw [E.map_eq_zero_iff]
  change z ∈ LinearMap.range (Q.subtype.baseChange (wittCharPRestrictedSubring p B l ρB hB M hM)) ⊔ (RingHom.ker c.toRingHom) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) ((wittCharPRestrictedSubring p B l ρB hB M hM) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P)) ↔ (tensorSurjectiveReduction (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) B c P (P ⧸ Q) Q.mkQ) z = 0
  rw [hk, LinearMap.mem_ker]
  rfl

end VasiuICM
