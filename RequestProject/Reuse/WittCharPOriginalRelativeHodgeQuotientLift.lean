import RequestProject.Reuse.WittCharPOriginalCanonicalIdealHodgeSquare
import RequestProject.Reuse.WittCharPCompatibleAugmentationKernel
import RequestProject.Reuse.WittCharPOriginalIdealHodgeInduction
noncomputable section
open TensorProduct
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

variable (a : B →+* A) (ra : l →+* k) (har : ρA.comp a = ra.comp ρB)
  (b : C →+* A) (rb : m →+* k) (hbr : ρA.comp b = rb.comp ρC)
  (hba : b.comp g = a) (hg : Function.Surjective g)
  (n : ℕ) (hn : (RingHom.ker a)^n = ⊥)

include hact hD hg hn hba in
theorem wittCharPOriginalCanonicalRelativeHodge_quotient_lift :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom ↥((RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) ⊓ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM))) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs));
  letI := Module.compHom ↥((RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) ⊓ (RingHom.ker (wittCharPRestrictedConstantCoeff p C m ρC hC L hL))) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs));
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P;
  ∀ y : (ringHomTensorRelativeHodge (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P ((RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p C m ρC hC L hL)) • (⊤ : Submodule (wittCharPRestrictedSubring p C m ρC hC L hL) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P))) (idealCoefficientTensorInclusion (wittCharPRestrictedSubring p A k ρA hA N hN) P (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)))), ∃ z : (ringHomTensorRelativeHodge (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P ((RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) (idealCoefficientTensorInclusion (wittCharPRestrictedSubring p A k ρA hA N hN) P (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)))),
    ((wittCharPOriginalCanonicalTestMaps p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD hproj).2 ⟨(idealCoefficientTensorInclusion (wittCharPRestrictedSubring p A k ρA hA N hN) P (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har))) z, z.property⟩ : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P) = (idealCoefficientTensorInclusion (wittCharPRestrictedSubring p A k ρA hA N hN) P (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr))) y := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom ↥((RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) ⊓ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM))) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs))
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs))
  letI := Module.compHom ↥((RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) ⊓ (RingHom.ker (wittCharPRestrictedConstantCoeff p C m ρC hC L hL))) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs))
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorSourceModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) P
  letI : IsLocalRing (wittCharPRestrictedSubring p A k ρA hA N hN) := wittCharPRestricted_isLocalRing p A k ρA hA N hN
  have hI : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) ≤ Ring.jacobson (wittCharPRestrictedSubring p A k ρA hA N hN) :=
    le_trans le_sup_left (wittCharPRestricted_kernel_prime_le_jacobson p A k ρA hA N hN)
  obtain ⟨d, c, e, he⟩ := originalWeakHodge_exists_normalCoordinates (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) hI Q hIP hproj
  have hK : (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) ≤ Ideal.comap (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) := by
    intro z hz
    exact ((wittCharPCompatibleAugmentationKernelMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL g s hgs a ra har b rb hbr hba) ⟨z, hz⟩).property
  have hKlift : ∀ y : (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)), ∃ x : (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)), (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) x = (y : (wittCharPRestrictedSubring p C m ρC hC L hL)) := by
    intro y
    obtain ⟨x, hx⟩ := wittCharPCompatibleAugmentationKernelMap_surjective p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL g s hgs a ra har b rb hbr hba hg n hn y
    exact ⟨x, congrArg (fun w : (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) => (w : (wittCharPRestrictedSubring p C m ρC hC L hL))) hx⟩
  have hKJlift : ∀ y : ↥((RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) ⊓ (RingHom.ker (wittCharPRestrictedConstantCoeff p C m ρC hC L hL))), ∃ x : ↥((RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) ⊓ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM))), (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) x = (y : (wittCharPRestrictedSubring p C m ρC hC L hL)) := by
    intro y
    let yk : (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) := ⟨y, y.property.1⟩
    obtain ⟨x, hx0, hx⟩ := wittCharPCompatibleAugmentationKernelMap_zero_head_lift p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL g s hgs a ra har b rb hbr hba hg n hn yk y.property.2
    refine ⟨⟨x, ⟨x.property, hx0⟩⟩, ?_⟩
    exact congrArg (fun w : (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) => (w : (wittCharPRestrictedSubring p C m ρC hC L hL))) hx
  intro y
  obtain ⟨z, hz⟩ := idealCoefficientRelativeHodgeMap_surjective (wittCharPRestrictedSubring p A k ρA hA N hN) (Fin d) (Fin c) P e (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs)) (fun x => congrArg (fun r : (wittCharPRestrictedSubring p A k ρA hA N hN) →+* (wittCharPRestrictedSubring p C m ρC hC L hL) => r x) (wittCharPRestrictedMap_comp p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs)) (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) (RingHom.ker (wittCharPRestrictedConstantCoeff p C m ρC hC L hL)) hK (fun x hx => (wittCharPRestrictedIdealMap p B l C m ρB hB ρC hC M L hM hL g s hgs ⟨x, hx⟩).property) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q he (fun x hx => (wittCharPRestrictedIdealMap p A k B l ρA hA ρB hB N M hN hM f t hft ⟨x, hx⟩).property) (fun x hx => (wittCharPRestrictedIdealMap p A k C m ρA hA ρC hC N L hN hL (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) ⟨x, hx⟩).property) hKlift hKJlift y
  refine ⟨z, ?_⟩
  have hs := wittCharPOriginalCanonicalRelativeHodge_square p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL f t hft g s hgs P Q hIP D F hact hD (Fin d) (Fin c) e (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a ra har)) (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b rb hbr)) hK he hproj z
  rw [hz] at hs
  exact hs.symm
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginalCanonicalRelativeHodge_quotient_lift
#print axioms VasiuICM.wittCharPOriginalCanonicalRelativeHodge_quotient_lift
