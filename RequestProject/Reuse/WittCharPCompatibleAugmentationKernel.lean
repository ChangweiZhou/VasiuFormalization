import RequestProject.Reuse.WittCompatibleAugmentationQuotient
import RequestProject.Reuse.WittCharPRestrictedRelativeKernel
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
  (q : B →+* C) (v : l →+* m) (hqv : ρC.comp q = v.comp ρB)
  (a : B →+* A) (r : l →+* k) (har : ρA.comp a = r.comp ρB)
  (b : C →+* A) (s : m →+* k) (hbs : ρA.comp b = s.comp ρC)
  (hba : b.comp q = a)

def wittCharPCompatibleAugmentationKernelMap : (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)) →ₛₗ[(wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL q v hqv)] (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs)) where
  toFun z := ⟨(wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL q v hqv) z, by
    apply (wittCharPRestrictedMap_kernel_coeff_iff p C m A k ρC hC ρA hA L N hL hN b s hbs _).mpr
    intro i
    have hz := (wittCharPRestrictedMap_kernel_coeff_iff p B l A k ρB hB ρA hA M N hM hN a r har z).mp z.property i
    change b (q (((z : (wittCharPRestrictedSubring p B l ρB hB M hM)) : WittVector p B).coeff i)) = 0
    exact (DFunLike.congr_fun hba _).trans hz⟩
  map_add' x y := Subtype.ext (map_add (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL q v hqv) (x : (wittCharPRestrictedSubring p B l ρB hB M hM)) (y : (wittCharPRestrictedSubring p B l ρB hB M hM)))
  map_smul' x z := Subtype.ext (map_mul (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL q v hqv) x (z : (wittCharPRestrictedSubring p B l ρB hB M hM)))

theorem wittCharPCompatibleAugmentationKernelMap_coeff (z : (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har))) (i : ℕ) :
    (((wittCharPCompatibleAugmentationKernelMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba z : (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs))) : (wittCharPRestrictedSubring p C m ρC hC L hL)) : WittVector p C).coeff i =
      q (((z : (wittCharPRestrictedSubring p B l ρB hB M hM)) : WittVector p B).coeff i) := rfl

theorem wittCharPCompatibleAugmentationKernelMap_surjective (hq : Function.Surjective q)
    (n : ℕ) (hn : (RingHom.ker a)^n = ⊥) :
    Function.Surjective (wittCharPCompatibleAugmentationKernelMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba) := by
  intro w
  obtain ⟨u, hu⟩ := wittCompatibleAugmentation_relative_lift A B C q a b hq hba p n hn ((wittCharPRestrictedRelativeKernelEquiv p C m A k ρC hC ρA hA L N hL hN b s hbs) w)
  refine ⟨(wittCharPRestrictedRelativeKernelEquiv p B l A k ρB hB ρA hA M N hM hN a r har).symm u, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hu

theorem wittCharPCompatibleAugmentationKernelMap_zero_head_lift (hq : Function.Surjective q)
    (n : ℕ) (hn : (RingHom.ker a)^n = ⊥)
    (w : (RingHom.ker (wittCharPRestrictedMap p C m A k ρC hC ρA hA L N hL hN b s hbs))) (hw : (((w : (wittCharPRestrictedSubring p C m ρC hC L hL)) : WittVector p C).coeff 0) = 0) :
    ∃ u : (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN a r har)), (((u : (wittCharPRestrictedSubring p B l ρB hB M hM)) : WittVector p B).coeff 0) = 0 ∧
      wittCharPCompatibleAugmentationKernelMap p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba u = w := by
  obtain ⟨u, hzero, hu⟩ := wittCompatibleAugmentation_relative_zero_head_lift A B C q a b hq hba p n hn ((wittCharPRestrictedRelativeKernelEquiv p C m A k ρC hC ρA hA L N hL hN b s hbs) w) hw
  refine ⟨(wittCharPRestrictedRelativeKernelEquiv p B l A k ρB hB ρA hA M N hM hN a r har).symm u, hzero, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hu
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPCompatibleAugmentationKernelMap
#print axioms VasiuICM.wittCharPCompatibleAugmentationKernelMap
#check @VasiuICM.wittCharPCompatibleAugmentationKernelMap_coeff
#print axioms VasiuICM.wittCharPCompatibleAugmentationKernelMap_coeff
#check @VasiuICM.wittCharPCompatibleAugmentationKernelMap_surjective
#print axioms VasiuICM.wittCharPCompatibleAugmentationKernelMap_surjective
#check @VasiuICM.wittCharPCompatibleAugmentationKernelMap_zero_head_lift
#print axioms VasiuICM.wittCharPCompatibleAugmentationKernelMap_zero_head_lift
