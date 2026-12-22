import RequestProject.Reuse.WittCharPRestrictedMapCoherence
import RequestProject.Reuse.WittCharPFullTestCoefficientFrame
import RequestProject.Reuse.WittFullKernelMap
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
theorem wittCharPOriginal_existsUnique_fullTestMaps :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  ∃! maps : ((ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P) →ₛₗ[(WittVector.map (p := p) g)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P)) × (↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)) →ₛₗ[(WittVector.map (p := p) g)] ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) • (⊤ : Submodule (WittVector p C) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P))) : Submodule (WittVector p C) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P))),
    (∀ q : ((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)), (maps.2 q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P)) = maps.1 (q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) ∧
    (∀ v : P, maps.1 (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P 1 v) = ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P 1 v) ∧
    (∀ q : Q, maps.2 (normalTensorEnlargedHodgeGenerator (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) P Q q) = normalTensorEnlargedHodgeGenerator (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) P Q q) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  obtain ⟨r0,s0,e,hQ,U,heD,heF⟩ := wittCharPOriginal_exists_normalOperators p A k ρA hA N hN P Q hIP D F hact hD hproj
  have hIJ : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) ≤ Ideal.comap (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) := by
    intro a ha
    exact ((wittCharPFullTestCoefficientKernelMap p A k B l ρA hA ρB hB N M hN hM f t hft) ⟨a,ha⟩).property
  have hIK : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) ≤ Ideal.comap (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) := by
    intro a ha
    exact ((wittCharPFullTestCoefficientKernelMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) ⟨a,ha⟩).property
  have hJK : (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) ≤ Ideal.comap (WittVector.map (p := p) g) (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) := by
    intro a ha
    exact ((wittFullKernelMap p B C g) ⟨a,ha⟩).property
  have hgf : ∀ a : (wittCharPRestrictedSubring p A k ρA hA N hN), (WittVector.map (p := p) g) ((wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) a) = (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) a := by
    intro a
    apply WittVector.ext
    intro n
    rfl
  let T := normalTensorTargetChange (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (WittVector p C) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) (WittVector.map (p := p) g) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (Fin r0) (Fin s0) P e
  let H := normalTensorEnlargedHodgeTargetChange (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (WittVector p C) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) (WittVector.map (p := p) g) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (Fin r0) (Fin s0) P e (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) Q hQ hIJ hIK hJK
  have hc : ∀ q : ((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)), (H q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P)) = T (q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)) := normalTensorEnlargedHodgeTargetChange_coe (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (WittVector p C) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) (WittVector.map (p := p) g) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (Fin r0) (Fin s0) P e (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) Q hQ hIJ hIK hJK
  have ht : ∀ v : P, T (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P 1 v) = ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P 1 v := by
    intro x
    simpa only [map_one] using! normalTensorTargetChange_tmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (WittVector p C) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) (WittVector.map (p := p) g) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (Fin r0) (Fin s0) P e hgf 1 x
  refine ⟨(T,H), ⟨hc,ht,?_⟩, ?_⟩
  · exact normalTensorEnlargedHodgeTargetChange_generator (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (WittVector p C) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) (WittVector.map (p := p) g) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (Fin r0) (Fin s0) P e (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) Q hQ hIJ hIK hJK hgf
  · intro maps hm
    have hT : maps.1 = T := by
      apply ringHomTensorSemilinearTarget_ext_tmul_one (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P (WittVector p C) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p C) (wittCharPFullTestCoefficientMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P) (WittVector.map (p := p) g)
      intro x
      exact (hm.2.1 x).trans (ht x).symm
    have hH : maps.2 = H := by
      apply LinearMap.ext
      intro q
      apply Subtype.ext
      exact (hm.1 q).trans ((congrArg (fun z => z (q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) hT).trans (hc q).symm)
    exact Prod.ext hT hH
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginal_existsUnique_fullTestMaps
#print axioms VasiuICM.wittCharPOriginal_existsUnique_fullTestMaps
