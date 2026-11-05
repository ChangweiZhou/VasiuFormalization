import RequestProject.Reuse.WittCharPCompatibleRelativeCokernelComposition

noncomputable section
open TensorProduct
open VasiuICM
namespace WittCharPCompatibleRelativeCokernelCompositionOriginalConsumer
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

universe uE uN
variable (E : Type uE) [CommRing E] [CharP E p]
  (n : Type uN) [Field n] [CharP n p] [PerfectRing n p]
  (ρE : E →+* n) (hE : Function.Surjective ρE)
  (O : ℕ) (hO : (RingHom.ker ρE)^O = ⊥)
  (u : C →+* E) (w : m →+* n) (huw : ρE.comp u = w.comp ρC)
  (c : E →+* A) (z : n →+* k) (hcz : ρA.comp c = z.comp ρE)
  (hcb : c.comp u = b)

variable
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)


include hact hD in
def wittCharPCompatibleRelativeCokernelComposite_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)));
  letI := Module.compHom (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw)));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p E n A k ρE hE ρA hA O N hO hN c z hcz)) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw)));
  letI := Module.compHom (wittRestrictedIdeal p E (RingHom.ker c)) (((wittCharPRestrictedSubring p E n ρE hE O hO).subtype).comp (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  ((wittRestrictedIdeal p B (RingHom.ker a)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P ⧸ (wittCharPRelativeDifferential p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj).range) →+ ((wittRestrictedIdeal p E (RingHom.ker c)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P ⧸ (wittCharPRelativeDifferential p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw)) A k ρA hA N hN c z hcz P Q hIP D F hact hD hproj).range) := by
  exact VasiuICM.wittCharPCompatibleRelativeCokernelComposite p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P E n ρE hE O hO u w huw c z hcz hcb Q hIP D F hact hD

include hact hD in
theorem wittCharPCompatibleRelativeCokernelComposite_mk_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)));
  letI := Module.compHom (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw)));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p E n A k ρE hE ρA hA O N hO hN c z hcz)) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw)));
  letI := Module.compHom (wittRestrictedIdeal p E (RingHom.ker c)) (((wittCharPRestrictedSubring p E n ρE hE O hO).subtype).comp (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  ∀ x : (wittRestrictedIdeal p B (RingHom.ker a)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P, (wittCharPCompatibleRelativeCokernelComposite p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P E n ρE hE O hO u w huw c z hcz hcb Q hIP D F hact hD hproj) (QuotientAddGroup.mk' (wittCharPRelativeDifferential p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj).range x) = (wittCharPCompatibleRelativeCokernelMap p A k B l E n ρA hA ρB hB ρE hE N M O hN hM hO (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw) a r har c z hcz (by rw [← RingHom.comp_assoc, hcb, hba]) f t hft P Q hIP D F hact hD hproj) (QuotientAddGroup.mk' (wittCharPRelativeDifferential p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj).range x) := by
  exact VasiuICM.wittCharPCompatibleRelativeCokernelComposite_mk p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P E n ρE hE O hO u w huw c z hcz hcb Q hIP D F hact hD

include hact hD in
theorem wittCharPCompatibleRelativeCokernelComposite_eq_map_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)));
  letI := Module.compHom (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw)));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p E n A k ρE hE ρA hA O N hO hN c z hcz)) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw)));
  letI := Module.compHom (wittRestrictedIdeal p E (RingHom.ker c)) (((wittCharPRestrictedSubring p E n ρE hE O hO).subtype).comp (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((u.comp q).comp f) ((w.comp v).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw))) P;
  (wittCharPCompatibleRelativeCokernelComposite p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P E n ρE hE O hO u w huw c z hcz hcb Q hIP D F hact hD hproj) = (wittCharPCompatibleRelativeCokernelMap p A k B l E n ρA hA ρB hB ρE hE N M O hN hM hO (u.comp q) (w.comp v) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE q v hqv u w huw) a r har c z hcz (by rw [← RingHom.comp_assoc, hcb, hba]) f t hft P Q hIP D F hact hD hproj) := by
  exact VasiuICM.wittCharPCompatibleRelativeCokernelComposite_eq_map p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P E n ρE hE O hO u w huw c z hcz hcb Q hIP D F hact hD

end WittCharPCompatibleRelativeCokernelCompositionOriginalConsumer
