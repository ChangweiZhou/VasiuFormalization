import RequestProject.Reuse.WittCharPArbitraryRelativeShiftHodgeZero

set_option pp.universes true
noncomputable section
namespace WittCharPArbitraryRelativeShiftHodgeZeroOriginalConsumer
open VasiuICM
universe uA uK uB uL uP uC uM
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (C : Type uC) [CommRing C] (g : B →+* C)
  (h2 : (RingHom.ker g)^2 = ⊥)


open TensorProduct
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (F0 : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)

variable (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q),
    (q : P) = (a : (wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F0 v)
include hact

theorem consume_wittCharPArbitraryRelativeTensorShift_hodge_tmul_zero (j : (wittRestrictedIdeal p B (RingHom.ker g))) (q : Q) :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    wittCharPArbitraryRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft C g h2 P F0 (j ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] (q : P)) = 0 :=
  VasiuICM.wittCharPArbitraryRelativeTensorShift_hodge_tmul_zero p A k B l ρA hA ρB hB N M hN hM f t hft C g h2 P F0 Q D hact j q

end WittCharPArbitraryRelativeShiftHodgeZeroOriginalConsumer
