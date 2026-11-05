import RequestProject.Reuse.WittCharPFullTestComparisonTmul
import RequestProject.Reuse.WittCharPFullRelativeTensorInclusion
import RequestProject.Reuse.WittCharPFullRelativeTensorEquiv
import RequestProject.Reuse.WittCharPArbitraryRelativeTensorInclusion
import RequestProject.Reuse.WittCharPFullAmbientFlatten
noncomputable section
namespace VasiuICM
universe uA uB uC uK uL uM uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥)
  (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)


variable (C : Type uC) [CommRing C] [CharP C p]
  (m : Type uM) [Field m] [CharP m p] [PerfectRing m p]
  (ρC : C →+* m) (hC : Function.Surjective ρC)
  (L : ℕ) (hL : (RingHom.ker ρC)^L = ⊥)
  (g : B →+* C) (s : l →+* m) (hgs : ρC.comp g = s.comp ρB)

open TensorProduct

include hact hD in
theorem wittCharPFullRelativeTensorInclusion_comparison :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra;
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) ((wittCharPRestrictedSubring p B l ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker g);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P;
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P);
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P;
  ∀ z : (wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P, (wittCharPFullAmbientFlatten p A k ρA hA N hN B f P) ((wittCharPFullRelativeTensorInclusion p A k ρA hA N hN B f (RingHom.ker g) P) ((wittCharPFullRelativeTensorEquiv p A k B l ρA hA ρB hB N M hN hM f t hft (RingHom.ker g) P) z)) = (wittCharPOriginalFullTestComparisonMaps p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).1 ((wittCharPArbitraryRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft C m ρC hC L hL g s hgs P) z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := (wittCharPFullCoefficientInclusion p A k ρA hA N hN).toAlgebra
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) ((wittCharPRestrictedSubring p B l ρB hB M hM).subtype.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := wittCharPFullRelativeScalarTower p A k B ρA hA N hN f (RingHom.ker g)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorSourceModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρA hA N hN) P)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) ((WittVector.map (p := p) f).comp (wittCharPFullCoefficientInclusion p A k ρA hA N hN)) P
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    rw [wittCharPFullRelativeTensorEquiv_tmul, wittCharPFullRelativeTensorInclusion_tmul,
      wittCharPFullAmbientFlatten_tmul, wittCharPArbitraryRelativeTensorInclusion_tmul]
    have ht := wittCharPOriginalFullTestComparisonMaps_tmul p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj ((wittCharPArbitraryRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft C m ρC hC L hL g s hgs).symm z : (wittCharPRestrictedSubring p B l ρB hB M hM)) x
    simp only [map_one, one_mul]
    exact ht.symm

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPFullRelativeTensorInclusion_comparison
#print axioms VasiuICM.wittCharPFullRelativeTensorInclusion_comparison
