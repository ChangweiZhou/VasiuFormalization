import RequestProject.Reuse.WittCharPRelativeWindowCokernelMap
import RequestProject.Reuse.WittCharPCompatibleRelativeDifferential
import RequestProject.Reuse.WittCharPRelativeWindowTensorNaturality
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uC uK uL uM uP uP2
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
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (u : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (u:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) u • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)

variable (P2 : Type uP2) [AddCommGroup P2] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P2]
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P2] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P2]
  (Q2 : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P2) (hIP2 : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P2) ≤ Q2)
  (D2 : Q2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P2) (F2 : P2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P2)
  (hact2 : ∀ (u : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P2) (q : Q2), (q:P2) = (u:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D2 q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) u • F2 v)
  (hD2 : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D2) = ⊤)

variable (u : P →ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] P2) (ha : ∀ q : Q, u (q:P) ∈ Q2)
  (haF : ∀ v, u (F v) = F2 (u v))
  (haD : ∀ q : Q, u (D q) = D2 ⟨u (q:P), ha q⟩)

include hact hD hact2 hD2 haF haD in
theorem wittCharPRelativeWindowCokernelMap_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q2 hIP2
  ∀ (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) (hproj2 : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P2 ⧸ Q2)),
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q2
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P2
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P2
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q2
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P2
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P2
  ∀ z : (wittCharPRelativeCokernel p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj), (wittCharPCompatibleRelativeCokernelMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2) ((wittCharPRelativeWindowCokernelMap p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 u ha haF haD hproj hproj2) z) = (wittCharPRelativeWindowCokernelMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv) A k ρA hA N hN b s hbs P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 u ha haF haD hproj hproj2) ((wittCharPCompatibleRelativeCokernelMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P Q hIP D F hact hD hproj) z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q2 hIP2
  intro hproj hproj2
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv))
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q2
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P2
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P2
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) Q2
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P2
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)) P2
  intro z
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    exact congrArg (wittCharPRelativeCokernelMk p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv) A k ρA hA N hN b s hbs P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2)
      (wittCharPRelativeWindowTensorMap_natural p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P P2 u z)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRelativeWindowCokernelMap_natural
#print axioms VasiuICM.wittCharPRelativeWindowCokernelMap_natural
