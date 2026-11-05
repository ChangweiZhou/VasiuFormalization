import RequestProject.Reuse.WittCharPFullCompatibleRelativeTensorMap
import RequestProject.Reuse.WittCharPCompatibleRelativeTensorReadback
import RequestProject.Reuse.WittCharPFullRelativeTensorEquiv
noncomputable section
namespace VasiuICM
open TensorProduct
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
theorem wittCharPFullCompatibleRelativeTensorMap_comparison :
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f));
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker a);
  letI := wittCharPFullRelativeScalarTower p A k C ρA hA N hN (q.comp f) (RingHom.ker b);
  ∀ z : (wittRestrictedIdeal p B (RingHom.ker a)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P, (wittCharPFullCompatibleRelativeTensorMap p A k ρA hA N hN B C q a b hba f P) ((wittCharPFullRelativeTensorEquiv p A k B l ρA hA ρB hB N M hN hM f t hft (RingHom.ker a) P) z) = (wittCharPFullRelativeTensorEquiv p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv) (RingHom.ker b) P) ((wittCharPCompatibleRelativeTensorMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P) z) := by
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (q.comp f))
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker a)
  letI := wittCharPFullRelativeScalarTower p A k C ρA hA N hN (q.comp f) (RingHom.ker b)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    rw [wittCharPFullRelativeTensorEquiv_tmul, wittCharPFullCompatibleRelativeTensorMap_tmul,
      wittCharPCompatibleRelativeTensorMap_tmul, wittCharPFullRelativeTensorEquiv_tmul]
    rfl
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFullCompatibleRelativeTensorMap_comparison
#print axioms VasiuICM.wittCharPFullCompatibleRelativeTensorMap_comparison
