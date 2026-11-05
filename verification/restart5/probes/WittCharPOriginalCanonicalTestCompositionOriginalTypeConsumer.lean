import RequestProject.Reuse.WittCharPOriginalCanonicalTestComposition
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

universe uE uN
variable (E : Type uE) [CommRing E] [CharP E p]
  (n : Type uN) [Field n] [CharP n p] [PerfectRing n p]
  (ρE : E →+* n) (hE : Function.Surjective ρE) (O : ℕ) (hO : (RingHom.ker ρE)^O = ⊥)
  (r : C →+* E) (v : m →+* n) (hrv : ρE.comp r = v.comp ρC)
include hact hD in
theorem consumer_wittCharPOriginalCanonicalTestMaps_comp_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO (r.comp (g.comp f)) (v.comp (s.comp t)) (wittTestResidueSquare_comp A k C m E n ρA ρC ρE (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO (r.comp (g.comp f)) (v.comp (s.comp t)) (wittTestResidueSquare_comp A k C m E n ρA ρC ρE (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv)) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((r.comp g).comp f) ((v.comp s).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv))) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((r.comp g).comp f) ((v.comp s).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv))) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO (r.comp (g.comp f)) (v.comp (s.comp t)) (wittTestResidueSquare_comp A k C m E n ρA ρC ρE (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO (r.comp (g.comp f)) (v.comp (s.comp t)) (wittTestResidueSquare_comp A k C m E n ρA ρC ρE (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((r.comp g).comp f) ((v.comp s).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv))) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((r.comp g).comp f) ((v.comp s).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv))) P
  let MBC := wittCharPOriginalCanonicalTestMaps p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj
  let MCE := wittCharPOriginalCanonicalTestMaps p A k C m E n ρA hA ρC hC ρE hE N L O hN hL hO (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv P Q hIP D F hact hD hproj
  let MBE := wittCharPOriginalCanonicalTestMaps p A k B l E n ρA hA ρB hB ρE hE N M O hN hM hO f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv) P Q hIP D F hact hD hproj;
  ∀ x : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P), MCE.1 (MBC.1 x) = MBE.1 x := by
  exact wittCharPOriginalCanonicalTestMaps_comp_apply p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD E n ρE hE O hO r v hrv

include hact hD in
theorem consumer_wittCharPOriginalCanonicalTestMaps_comp_hodge :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO (r.comp (g.comp f)) (v.comp (s.comp t)) (wittTestResidueSquare_comp A k C m E n ρA ρC ρE (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO (r.comp (g.comp f)) (v.comp (s.comp t)) (wittTestResidueSquare_comp A k C m E n ρA ρC ρE (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv)) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((r.comp g).comp f) ((v.comp s).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv))) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((r.comp g).comp f) ((v.comp s).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv))) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO (r.comp (g.comp f)) (v.comp (s.comp t)) (wittTestResidueSquare_comp A k C m E n ρA ρC ρE (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO (r.comp (g.comp f)) (v.comp (s.comp t)) (wittTestResidueSquare_comp A k C m E n ρA ρC ρE (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((r.comp g).comp f) ((v.comp s).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv))) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p E n ρE hE O hO) (wittCharPRestrictedMap p A k E n ρA hA ρE hE N O hN hO ((r.comp g).comp f) ((v.comp s).comp t) (wittTestResidueSquare_comp A k B l E n ρA ρB ρE f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv))) P
  let MBC := wittCharPOriginalCanonicalTestMaps p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj
  let MCE := wittCharPOriginalCanonicalTestMaps p A k C m E n ρA hA ρC hC ρE hE N L O hN hL hO (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) r v hrv P Q hIP D F hact hD hproj
  let MBE := wittCharPOriginalCanonicalTestMaps p A k B l E n ρA hA ρB hB ρE hE N M O hN hM hO f t hft (r.comp g) (v.comp s) (wittTestResidueSquare_comp B l C m E n ρB ρC ρE g s hgs r v hrv) P Q hIP D F hact hD hproj;
  ∀ q : ((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)), MCE.2 (MBC.2 q) = MBE.2 q := by
  exact wittCharPOriginalCanonicalTestMaps_comp_hodge p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD E n ρE hE O hO r v hrv

end VasiuICM
