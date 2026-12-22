import RequestProject.Reuse.WittCharPFullCoefficientFrame
import RequestProject.Reuse.RingHomScalarExtensionData
import Mathlib.LinearAlgebra.TensorProduct.Tower
noncomputable section
namespace VasiuICM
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

theorem wittCharPFullRelativeScalar_compat :
  (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) = (WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN) := by
  rfl

def wittCharPFullRelativeScalarTower :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  IsScalarTower (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittRestrictedIdeal p B K) := by
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  constructor
  intro r w z
  apply Subtype.ext
  change (WittVector.map (p := p) f) ((wittCharPFullCoefficientInclusion p A k ρA hA N hN) r * w) * (z : (WittVector p B)) =
    (WittVector.map (p := p) f) ((wittCharPFullCoefficientInclusion p A k ρA hA N hN) r) * ((WittVector.map (p := p) f) w * (z : (WittVector p B)))
  rw [map_mul, mul_assoc]

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]

def wittCharPFullRelativeTensorEquiv :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := (wittCharPFullRelativeScalarTower p A k B l ρA hA ρB hB N M hN hM f t hft K);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  (wittRestrictedIdeal p B K) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P ≃ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] (wittRestrictedIdeal p B K) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P) := by
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := (wittCharPFullRelativeScalarTower p A k B l ρA hA ρB hB N M hN hM f t hft K)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  exact ((TensorProduct.AlgebraTensorModule.cancelBaseChange (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (WittVector p A) (wittRestrictedIdeal p B K) P).symm).restrictScalars (wittCharPRestrictedSubring p A k ρA hA N hN)

theorem wittCharPFullRelativeTensorEquiv_tmul (z : (wittRestrictedIdeal p B K)) (x : P) :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := (wittCharPFullRelativeScalarTower p A k B l ρA hA ρB hB N M hN hM f t hft K);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  (wittCharPFullRelativeTensorEquiv p A k B l ρA hA ρB hB N M hN hM f t hft K P) (z ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x) =
    z ⊗ₜ[(WittVector p A)] (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P 1 x) := by
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := (wittCharPFullRelativeScalarTower p A k B l ρA hA ρB hB N M hN hM f t hft K)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (WittVector p A) z x

theorem wittCharPFullRelativeTensorEquiv_symm_tmul (z : (wittRestrictedIdeal p B K)) (w : (WittVector p A)) (x : P) :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := (wittCharPFullRelativeScalarTower p A k B l ρA hA ρB hB N M hN hM f t hft K);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  (wittCharPFullRelativeTensorEquiv p A k B l ρA hA ρB hB N M hN hM f t hft K P).symm (z ⊗ₜ[(WittVector p A)] (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P w x)) =
    (w • z) ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x := by
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittRestrictedIdeal p B K) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p B K) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := (wittCharPFullRelativeScalarTower p A k B l ρA hA ρB hB N M hN hM f t hft K)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (WittVector p A) z x w

end VasiuICM
