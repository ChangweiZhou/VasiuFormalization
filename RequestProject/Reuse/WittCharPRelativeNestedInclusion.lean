import RequestProject.Reuse.WittRelativeIdealInclusion
import RequestProject.Reuse.WittCharPArbitraryRelativeTensorInclusion
noncomputable section
namespace VasiuICM
universe uA uB uC uK uL uM uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (C : Type uC) [CommRing C] [CharP C p]
  (m : Type uM) [Field m] [CharP m p] [PerfectRing m p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (ρC : C →+* m) (hC : Function.Surjective ρC)
  (N M L : ℕ) (hN : (RingHom.ker ρA)^N = ⊥)
  (hM : (RingHom.ker ρB)^M = ⊥) (hL : (RingHom.ker ρC)^L = ⊥)
  (q : B →+* C) (v : l →+* m) (hqv : ρC.comp q = v.comp ρB)
  (a : B →+* A) (r : l →+* k) (har : ρA.comp a = r.comp ρB)
  (b : C →+* A) (s : m →+* k) (hbs : ρA.comp b = s.comp ρC)
  (hba : b.comp q = a)

variable (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]

open TensorProduct

theorem wittCharPRelativeNestedTensor_inclusion :
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL q v hqv)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker q)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  ∀ z : (wittRestrictedIdeal p B (RingHom.ker q)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P, (wittCharPArbitraryRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P) ((wittRelativeIdealInclusionTensor p (wittCharPRestrictedSubring p A k ρA hA N hN) B (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) (RingHom.ker q) (RingHom.ker a) (by intro z hz; change q z = 0 at hz; change a z = 0; have he := DFunLike.congr_fun hba z; simpa only [RingHom.comp_apply, hz, map_zero] using! he.symm) P) z) = (wittCharPArbitraryRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft C m ρC hC L hL q v hqv P) z := by
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL q v hqv)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker q)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end VasiuICM
