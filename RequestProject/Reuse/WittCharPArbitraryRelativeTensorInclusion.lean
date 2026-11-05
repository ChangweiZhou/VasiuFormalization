import RequestProject.Reuse.WittCharPRestrictedRelativeKernelLinear
import RequestProject.Reuse.IdealCoefficientHodgeCoordinates
noncomputable section
namespace VasiuICM
universe uA uK uB uL uC uM uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (C : Type uC) [CommRing C] [CharP C p]
  (m : Type uM) [Field m] [CharP m p] [PerfectRing m p]
  (ρC : C →+* m) (hC : Function.Surjective ρC)
  (L : ℕ) (hL : (RingHom.ker ρC)^L = ⊥)
  (g : B →+* C) (s : l →+* m) (hgs : ρC.comp g = s.comp ρB)

def wittCharPArbitraryRelativeKernelEquiv :
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)) ≃ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] (wittRestrictedIdeal p B (RingHom.ker g)) := by
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  exact wittCharPRestrictedRelativeKernelLinearEquiv p B l C m ρB hB ρC hC M L hM hL g s hgs (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)

open TensorProduct
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]

def wittCharPArbitraryRelativeTensorInclusion :
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  (wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P →ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] (wittCharPRestrictedSubring p B l ρB hB M hM) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P := by
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  exact (idealCoefficientTensorInclusion (wittCharPRestrictedSubring p A k ρA hA N hN) P (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs))).comp ((wittCharPArbitraryRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft C m ρC hC L hL g s hgs).symm.rTensor P).toLinearMap

theorem wittCharPArbitraryRelativeTensorInclusion_tmul (z : (wittRestrictedIdeal p B (RingHom.ker g))) (x : P) :
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  (wittCharPArbitraryRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft C m ρC hC L hL g s hgs P) (z ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x) = ((wittCharPArbitraryRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft C m ρC hC L hL g s hgs).symm z : (wittCharPRestrictedSubring p B l ρB hB M hM)) ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x := rfl

end VasiuICM
