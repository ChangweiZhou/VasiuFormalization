import RequestProject.Reuse.WittCharPFullRelativeTensorEquiv
noncomputable section
namespace VasiuICM
namespace FullRelativeTensorOriginalConsumer
open TensorProduct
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

variable (K : Ideal B)


theorem wittCharPFullRelativeScalar_compat_originalType :
  (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) = (WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN) := by
  exact VasiuICM.wittCharPFullRelativeScalar_compat p A k B l ρA hA ρB hB N M hN hM f t hft

def wittCharPFullRelativeScalarTower_originalType :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  IsScalarTower (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittRestrictedIdeal p B K) := by
  exact VasiuICM.wittCharPFullRelativeScalarTower p A k B ρA hA N hN f K

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]

def wittCharPFullRelativeTensorEquiv_originalType :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := (wittCharPFullRelativeScalarTower p A k B ρA hA N hN f K);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  (wittRestrictedIdeal p B K) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P ≃ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] (wittRestrictedIdeal p B K) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P) := by
  exact VasiuICM.wittCharPFullRelativeTensorEquiv p A k B l ρA hA ρB hB N M hN hM f t hft K P

theorem wittCharPFullRelativeTensorEquiv_tmul_originalType (z : (wittRestrictedIdeal p B K)) (x : P) :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := (wittCharPFullRelativeScalarTower p A k B ρA hA N hN f K);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  (wittCharPFullRelativeTensorEquiv p A k B l ρA hA ρB hB N M hN hM f t hft K P) (z ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x) =
    z ⊗ₜ[(WittVector p A)] (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P 1 x) := by
  exact VasiuICM.wittCharPFullRelativeTensorEquiv_tmul p A k B l ρA hA ρB hB N M hN hM f t hft K P z x

theorem wittCharPFullRelativeTensorEquiv_symm_tmul_originalType (z : (wittRestrictedIdeal p B K)) (w : (WittVector p A)) (x : P) :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := (wittCharPFullRelativeScalarTower p A k B ρA hA N hN f K);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  (wittCharPFullRelativeTensorEquiv p A k B l ρA hA ρB hB N M hN hM f t hft K P).symm (z ⊗ₜ[(WittVector p A)] (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P w x)) =
    (w • z) ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x := by
  exact VasiuICM.wittCharPFullRelativeTensorEquiv_symm_tmul p A k B l ρA hA ρB hB N M hN hM f t hft K P z w x

end FullRelativeTensorOriginalConsumer
end VasiuICM
