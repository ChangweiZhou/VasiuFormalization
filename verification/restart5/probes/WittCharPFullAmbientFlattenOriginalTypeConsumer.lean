import RequestProject.Reuse.WittCharPFullAmbientFlatten
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uK uB uP
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρA : A →+* k) (hA : Function.Surjective ρA) (N : ℕ) (hN : (RingHom.ker ρA)^N = ⊥)
  (B : Type uB) [CommRing B] (f : A →+* B)
  (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
example :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P;
  (ringHomTensorCarrier (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)) ≃ₗ[(WittVector p B)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P) := wittCharPFullAmbientFlatten p A k ρA hA N hN B f P

example (v : (WittVector p B)) (w : (WittVector p A)) (x : P) :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P;
  wittCharPFullAmbientFlatten p A k ρA hA N hN B f P (ringHomTensorTmul (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P) v (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P w x)) =
    ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P ((WittVector.map (p := p) f) w * v) x := wittCharPFullAmbientFlatten_tmul p A k ρA hA N hN B f P v w x

example (v : (WittVector p B)) (x : P) :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P;
  (wittCharPFullAmbientFlatten p A k ρA hA N hN B f P).symm (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P v x) =
    ringHomTensorTmul (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P) v (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P 1 x) := wittCharPFullAmbientFlatten_symm_tmul p A k ρA hA N hN B f P v x

end VasiuICM
