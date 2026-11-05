import RequestProject.Reuse.WittCharPOriginalCanonicalTestOperators
import RequestProject.Reuse.WittCharPOriginalCanonicalTestMaps
import RequestProject.Reuse.NormalTensorEnlargedOriginalReadbackSquares
import RequestProject.Reuse.WittCharPOriginalNormalOperators
import RequestProject.Reuse.NormalTensorEnlargedHodgeTargetChange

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
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
  (g : B →+* C) (s : l →+* m) (hgs : ρC.comp g = s.comp ρB)

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)

include hact hD in
theorem wittCharPOriginalCanonicalTestMaps_operators :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  let opB := wittCharPOriginalCanonicalTestOperators p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  let opC := wittCharPOriginalCanonicalTestOperators p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) P Q hIP D F hact hD hproj
  let maps := wittCharPOriginalCanonicalTestMaps p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj;
  (∀ v : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P), maps.1 (opB.1 v) = opC.1 (maps.1 v)) ∧
  (∀ q : ((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)), maps.1 (opB.2 q) = opC.2 (maps.2 q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  let opB := wittCharPOriginalCanonicalTestOperators p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  let opC := wittCharPOriginalCanonicalTestOperators p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) P Q hIP D F hact hD hproj
  let maps := wittCharPOriginalCanonicalTestMaps p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj
  have hsB := wittCharPOriginalCanonicalTestOperators_spec p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  have hsC := wittCharPOriginalCanonicalTestOperators_spec p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) P Q hIP D F hact hD hproj
  have hsM := wittCharPOriginalCanonicalTestMaps_spec p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj
  have hσ : ∀ a : (wittCharPRestrictedSubring p B l ρB hB M hM), (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) ((wittCharPRestrictedFrobenius p B l ρB hB M hM) a) = (wittCharPRestrictedFrobenius p C m ρC hC L hL) ((wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) a) :=
    fun a => (wittCharPRestrictedMap_operators p B l C m ρB hB ρC hC M L hM hL g s hgs a).1
  have hi : ∀ a : (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)), ((wittCharPRestrictedIdealMap p B l C m ρB hB ρC hC M L hM hL g s hgs) a : (wittCharPRestrictedSubring p C m ρC hC L hL)) = (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) (a : (wittCharPRestrictedSubring p B l ρB hB M hM)) := fun _ => rfl
  have hδ : ∀ a : (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)), (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) ((wittCharPRestrictedDividedFrobenius p B l ρB hB M hM) a) = (wittCharPRestrictedDividedFrobenius p C m ρC hC L hL) ((wittCharPRestrictedIdealMap p B l C m ρB hB ρC hC M L hM hL g s hgs) a) :=
    wittCharPRestrictedMap_divided p B l C m ρB hB ρC hC M L hM hL g s hgs
  exact normalTensorEnlarged_original_readback_squares (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P Q (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) (RingHom.ker (wittCharPRestrictedConstantCoeff p C m ρC hC L hL)) (wittCharPRestrictedFrobenius p B l ρB hB M hM) (wittCharPRestrictedFrobenius p C m ρC hC L hL) hσ (wittCharPRestrictedDividedFrobenius p B l ρB hB M hM) (wittCharPRestrictedDividedFrobenius p C m ρC hC L hL) (wittCharPRestrictedIdealMap p B l C m ρB hB ρC hC M L hM hL g s hgs) hi hδ F D
    maps.1 maps.2 opB.1 opC.1 opB.2 opC.2 hsM.1 hsM.2.1 hsM.2.2 hsB.1 hsC.1 hsB.2.1 hsC.2.1 hsB.2.2.1 hsC.2.2.1
end VasiuICM
