import RequestProject.Reuse.TensorResidueQuotientKernel
import RequestProject.Reuse.WittCharPFullCoefficientFrame
import RequestProject.Reuse.WittCharPOriginalTangentModule
import RequestProject.Reuse.RingHomScalarExtensionData
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)

def wittCharPFullCoefficientReduction :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) →ₛₗ[(WittVector.constantCoeff : (WittVector p A) →+* A)] (P ⧸ Q) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP)
  let c : (WittVector p A) →ₐ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] A := { (WittVector.constantCoeff : (WittVector p A) →+* A) with commutes' := fun r => rfl }
  exact tensorResidueQuotientReduction (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) A c P Q ((wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP).restrictScalars (wittCharPRestrictedSubring p A k ρ hρ n hn)) (wittCharPOriginalTangentBaseChangeEquiv_tmul p A k ρ hρ n hn P Q hIP)

theorem wittCharPFullCoefficientReduction_tmul :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  ∀ (w : (WittVector p A)) (x : P), (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP) (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P w x) = (WittVector.constantCoeff : (WittVector p A) →+* A) w • Q.mkQ x := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP)
  let c : (WittVector p A) →ₐ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] A := { (WittVector.constantCoeff : (WittVector p A) →+* A) with commutes' := fun r => rfl }
  intro w x
  exact tensorResidueQuotientReduction_tmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) A c P Q ((wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP).restrictScalars (wittCharPRestrictedSubring p A k ρ hρ n hn)) (wittCharPOriginalTangentBaseChangeEquiv_tmul p A k ρ hρ n hn P Q hIP) w x

theorem wittCharPFullCoefficientReduction_surjective :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  Function.Surjective (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP)
  let c : (WittVector p A) →ₐ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] A := { (WittVector.constantCoeff : (WittVector p A) →+* A) with commutes' := fun r => rfl }
  exact tensorResidueQuotientReduction_surjective (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) A c P Q ((wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP).restrictScalars (wittCharPRestrictedSubring p A k ρ hρ n hn)) (wittCharPOriginalTangentBaseChangeEquiv_tmul p A k ρ hρ n hn P Q hIP) (WittVector.constantCoeff_surjective p)

theorem wittCharPFullCoefficientReduction_kernel :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔
    (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) = LinearMap.ker (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP)
  let c : (WittVector p A) →ₐ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] A := { (WittVector.constantCoeff : (WittVector p A) →+* A) with commutes' := fun r => rfl }
  exact tensorResidueQuotientReduction_kernel (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) A c P Q ((wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP).restrictScalars (wittCharPRestrictedSubring p A k ρ hρ n hn)) (wittCharPOriginalTangentBaseChangeEquiv_tmul p A k ρ hρ n hn P Q hIP) (WittVector.constantCoeff_surjective p)

end VasiuICM
