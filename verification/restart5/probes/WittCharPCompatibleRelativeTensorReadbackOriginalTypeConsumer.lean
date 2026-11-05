import RequestProject.Reuse.WittCharPCompatibleRelativeTensorReadback

noncomputable section
open VasiuICM
namespace WittCharPCompatibleRelativeTensorReadbackOriginalConsumer
section Coefficients
universe uA0 uB0 uC0
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA0) (B : Type uB0) (C : Type uC0)
  [CommRing A] [CommRing B] [CommRing C]
  (q : B →+* C) (a : B →+* A) (b : C →+* A) (hba : b.comp q = a)

/-- Literal restricted Witt coefficient map for compatible augmentations. -/
def wittCompatibleAugmentationRelativeMap_originalType :
    wittRestrictedIdeal p B (RingHom.ker a) →ₛₗ[WittVector.map (p := p) q]
      wittRestrictedIdeal p C (RingHom.ker b) := by
  exact VasiuICM.wittCompatibleAugmentationRelativeMap p A B C q a b hba

theorem wittCompatibleAugmentationRelativeMap_coe_originalType (z : wittRestrictedIdeal p B (RingHom.ker a)) :
    (wittCompatibleAugmentationRelativeMap p A B C q a b hba z : WittVector p C) =
      WittVector.map q (z : WittVector p B) := by
  exact VasiuICM.wittCompatibleAugmentationRelativeMap_coe p A B C q a b hba z
end Coefficients
end WittCharPCompatibleRelativeTensorReadbackOriginalConsumer

open VasiuICM
namespace WittCharPCompatibleRelativeTensorReadbackOriginalConsumer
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

theorem wittCharPCompatibleRelativeTensorMap_tmul_originalType (z : (wittRestrictedIdeal p B (RingHom.ker a))) (x : P) :
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (wittCharPRestrictedSubring p C m ρC hC L hL) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv));
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (((wittCharPRestrictedSubring p C m ρC hC L hL).subtype).comp (wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL (q.comp f) (v.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft q v hqv)));
  (wittCharPCompatibleRelativeTensorMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P) (z ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x) = (wittCompatibleAugmentationRelativeMap p A B C q a b hba z) ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x := by
  exact VasiuICM.wittCharPCompatibleRelativeTensorMap_tmul p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P z x

end WittCharPCompatibleRelativeTensorReadbackOriginalConsumer
