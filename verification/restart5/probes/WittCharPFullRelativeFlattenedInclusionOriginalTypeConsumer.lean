import RequestProject.Reuse.WittCharPFullRelativeFlattenedInclusion
noncomputable section
open TensorProduct
namespace VasiuICM
namespace WittCharPFullRelativeFlattenedInclusionOriginalConsumer
universe uA uk uB uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (B : Type uB) [CommRing B] (f : A →+* B) (K : Ideal B)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]


def wittCharPFullRelativeFlattenedInclusion_originalType :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  ((wittRestrictedIdeal p B K) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) →+ (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P) := by
  exact VasiuICM.wittCharPFullRelativeFlattenedInclusion p A k ρ hρ n hn B f K P

theorem wittCharPFullRelativeFlattenedInclusion_injective_originalType [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P;
  Function.Injective (wittCharPFullRelativeFlattenedInclusion p A k ρ hρ n hn B f K P) := by
  exact VasiuICM.wittCharPFullRelativeFlattenedInclusion_injective p A k ρ hρ n hn B f K P

end WittCharPFullRelativeFlattenedInclusionOriginalConsumer
end VasiuICM
