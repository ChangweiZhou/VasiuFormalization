import RequestProject.Reuse.WittFullCompatibleRelativeTensorMap
import RequestProject.Reuse.WittCharPFullCoefficientFrame
import RequestProject.Reuse.RingHomScalarExtensionData
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uK uB uC uP
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρA : A →+* k) (hA : Function.Surjective ρA) (N : ℕ) (hN : (RingHom.ker ρA)^N = ⊥)
  (B : Type uB) [CommRing B] (C : Type uC) [CommRing C]
  (q : B →+* C) (a : B →+* A) (b : C →+* A) (hba : b.comp q = a) (f : A →+* B)
  (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
def wittCharPFullCompatibleRelativeTensorMap :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f));
  (wittRestrictedIdeal p B (RingHom.ker a)) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P) →ₗ[(WittVector p A)] (wittRestrictedIdeal p C (RingHom.ker b)) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f))
  exact wittFullCompatibleRelativeTensorMap p A B C q a b hba f (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)

theorem wittCharPFullCompatibleRelativeTensorMap_tmul :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f));
  ∀ (z : (wittRestrictedIdeal p B (RingHom.ker a))) (x : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)), wittCharPFullCompatibleRelativeTensorMap p A k ρA hA N hN B C q a b hba f P (z ⊗ₜ[(WittVector p A)] x) =
    (wittFullCompatibleRelativeCoefficientMap p A B C q a b hba f z) ⊗ₜ[(WittVector p A)] x := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f))
  intro z x
  rfl
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFullCompatibleRelativeTensorMap
#print axioms VasiuICM.wittCharPFullCompatibleRelativeTensorMap
#check @VasiuICM.wittCharPFullCompatibleRelativeTensorMap_tmul
#print axioms VasiuICM.wittCharPFullCompatibleRelativeTensorMap_tmul
