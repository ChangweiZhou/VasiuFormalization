import RequestProject.Reuse.WittCharPOriginalCanonicalTestMaps
import RequestProject.Reuse.NormalTensorTargetChange
noncomputable section
namespace VasiuICM
universe uA uB uC uK uL uM uP ui uj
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

variable (i : Type ui) (j : Type uj) [Fintype i] [Fintype j]
  (e : ((i → (wittCharPRestrictedSubring p A k ρA hA N hN)) × (j → (wittCharPRestrictedSubring p A k ρA hA N hN))) ≃ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] P)

include hact hD in
theorem wittCharPOriginalCanonicalTestMaps_eq_normalTargetChange :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P;
  (wittCharPOriginalCanonicalTestMaps p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj).1 = normalTensorTargetChange (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) i j P e := by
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
  apply ringHomTensorSemilinearTarget_ext_tmul_one (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P (wittCharPRestrictedSubring p C m ρC hC L hL) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P) (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)
  intro v
  have hc : ∀ a, (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) ((wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) a) = (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) a := by
    intro a
    exact congrArg (fun r : (wittCharPRestrictedSubring p A k ρA hA N hN) →+* (wittCharPRestrictedSubring p C m ρC hC L hL) => r a) (wittCharPRestrictedMap_comp p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs)
  rw [normalTensorTargetChange_tmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) i j P e hc 1 v, map_one]
  exact (wittCharPOriginalCanonicalTestMaps_spec p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj).2.1 v

include hact hD in
theorem wittCharPOriginalCanonicalTestMaps_coordinates :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P;
  ∀ z : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P,
    normalOriginalSourceBaseChange (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) i j P e ((wittCharPOriginalCanonicalTestMaps p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj).1 z) =
      finiteCoordinateReduction (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) i j (normalOriginalSourceBaseChange (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) i j P e z) := by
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
  intro z
  rw [wittCharPOriginalCanonicalTestMaps_eq_normalTargetChange p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD i j e hproj]
  simp only [normalTensorTargetChange, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginalCanonicalTestMaps_eq_normalTargetChange
#print axioms VasiuICM.wittCharPOriginalCanonicalTestMaps_eq_normalTargetChange
#check @VasiuICM.wittCharPOriginalCanonicalTestMaps_coordinates
#print axioms VasiuICM.wittCharPOriginalCanonicalTestMaps_coordinates
