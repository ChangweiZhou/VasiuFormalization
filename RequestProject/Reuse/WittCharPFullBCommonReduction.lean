import RequestProject.Reuse.TensorSurjectiveReductionKernel
import RequestProject.Reuse.TensorResidueTargetEquiv
import RequestProject.Reuse.WittCharPFullCoefficientReduction
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uP uB
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)


variable (B : Type uB) [CommRing B] (f : A →+* B)

def wittCharPFullBCommonReduction :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP;
  (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P) →ₛₗ[(WittVector.constantCoeff : (WittVector p B) →+* B)] (B ⊗[A] (P ⧸ Q)) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP
  letI := ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (f.comp (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)).toAlgebra
  letI : IsScalarTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρ hρ n hn) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff_surjective p A k ρ hρ n hn)
  let c : (WittVector p B) →ₐ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] B := { (WittVector.constantCoeff : (WittVector p B) →+* B) with commutes' := fun _ => rfl }
  let E := tensorResidueTargetEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) A B (P ⧸ Q)

  exact E.toLinearMap.comp (tensorSurjectiveReduction (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) B c P (P ⧸ Q) Q.mkQ)

theorem wittCharPFullBCommonReduction_tmul :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP;
  ∀ (b : (WittVector p B)) (x : P), wittCharPFullBCommonReduction p A k ρ hρ n hn P Q hIP B f (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P b x) = (WittVector.constantCoeff : (WittVector p B) →+* B) b ⊗ₜ[A] Q.mkQ x := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP
  letI := ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (f.comp (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)).toAlgebra
  letI : IsScalarTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρ hρ n hn) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff_surjective p A k ρ hρ n hn)
  let c : (WittVector p B) →ₐ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] B := { (WittVector.constantCoeff : (WittVector p B) →+* B) with commutes' := fun _ => rfl }
  let E := tensorResidueTargetEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) A B (P ⧸ Q)

  intro b x
  exact tensorResidueTargetEquiv_tmul (wittCharPRestrictedSubring p A k ρ hρ n hn) A B (P ⧸ Q) ((WittVector.constantCoeff : (WittVector p B) →+* B) b) (Q.mkQ x)

theorem wittCharPFullBCommonReduction_surjective :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP;
  Function.Surjective (wittCharPFullBCommonReduction p A k ρ hρ n hn P Q hIP B f) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP
  letI := ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (f.comp (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)).toAlgebra
  letI : IsScalarTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρ hρ n hn) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff_surjective p A k ρ hρ n hn)
  let c : (WittVector p B) →ₐ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] B := { (WittVector.constantCoeff : (WittVector p B) →+* B) with commutes' := fun _ => rfl }
  let E := tensorResidueTargetEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) A B (P ⧸ Q)

  exact E.surjective.comp (tensorSurjectiveReduction_surjective (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) B c P (P ⧸ Q) Q.mkQ (WittVector.constantCoeff_surjective p) Q.mkQ_surjective)

theorem wittCharPFullBCommonReduction_kernel :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP;
  (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P))) = LinearMap.ker (wittCharPFullBCommonReduction p A k ρ hρ n hn P Q hIP B f) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := f.toAlgebra
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP
  letI := ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (f.comp (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)).toAlgebra
  letI : IsScalarTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρ hρ n hn) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff_surjective p A k ρ hρ n hn)
  let c : (WittVector p B) →ₐ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] B := { (WittVector.constantCoeff : (WittVector p B) →+* B) with commutes' := fun _ => rfl }
  let E := tensorResidueTargetEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) A B (P ⧸ Q)

  have hk := tensorSurjectiveReduction_kernel (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) B c P (P ⧸ Q) Q.mkQ (WittVector.constantCoeff_surjective p) Q.mkQ_surjective Q (Submodule.ker_mkQ Q).symm
  ext z
  change z ∈ (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P))) ↔ E ((tensorSurjectiveReduction (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) B c P (P ⧸ Q) Q.mkQ) z) = 0
  rw [E.map_eq_zero_iff]
  change z ∈ LinearMap.range (Q.subtype.baseChange (WittVector p B)) ⊔ (RingHom.ker c.toRingHom) • (⊤ : Submodule (WittVector p B) ((WittVector p B) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P)) ↔ (tensorSurjectiveReduction (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) B c P (P ⧸ Q) Q.mkQ) z = 0
  rw [hk, LinearMap.mem_ker]
  rfl

end VasiuICM
