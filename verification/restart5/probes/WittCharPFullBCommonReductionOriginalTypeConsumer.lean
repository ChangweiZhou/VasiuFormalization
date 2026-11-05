import RequestProject.Reuse.WittCharPFullBCommonReduction
noncomputable section
open TensorProduct
namespace VasiuICM
namespace WittCharPFullBCommonReductionOriginalConsumer
universe uA uk uP uB
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)


variable (B : Type uB) [CommRing B] (f : A →+* B)


def wittCharPFullBCommonReduction_originalType :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP;
  (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P) →ₛₗ[(WittVector.constantCoeff : (WittVector p B) →+* B)] (B ⊗[A] (P ⧸ Q)) := by
  exact VasiuICM.wittCharPFullBCommonReduction p A k ρ hρ n hn P Q hIP B f

theorem wittCharPFullBCommonReduction_tmul_originalType :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP;
  ∀ (b : (WittVector p B)) (x : P), wittCharPFullBCommonReduction p A k ρ hρ n hn P Q hIP B f (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P b x) = (WittVector.constantCoeff : (WittVector p B) →+* B) b ⊗ₜ[A] Q.mkQ x := by
  exact VasiuICM.wittCharPFullBCommonReduction_tmul p A k ρ hρ n hn P Q hIP B f

theorem wittCharPFullBCommonReduction_surjective_originalType :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP;
  Function.Surjective (wittCharPFullBCommonReduction p A k ρ hρ n hn P Q hIP B f) := by
  exact VasiuICM.wittCharPFullBCommonReduction_surjective p A k ρ hρ n hn P Q hIP B f

theorem wittCharPFullBCommonReduction_kernel_originalType :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := f.toAlgebra;
  letI := wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP;
  (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P))) = LinearMap.ker (wittCharPFullBCommonReduction p A k ρ hρ n hn P Q hIP B f) := by
  exact VasiuICM.wittCharPFullBCommonReduction_kernel p A k ρ hρ n hn P Q hIP B f

end WittCharPFullBCommonReductionOriginalConsumer
end VasiuICM
