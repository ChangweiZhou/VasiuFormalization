import RequestProject.Reuse.WittCharPArbitraryRelativeTensorInclusion
import RequestProject.Reuse.WittCharPArbitraryRelativeTensorShift
import RequestProject.Reuse.WittCharPWeakWindowFrobeniusRelation
import RequestProject.Reuse.WittSquareZeroRelativeScalars

noncomputable section
namespace VasiuICM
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

/-- The native relative shift vanishes on the original Hodge tensor generators.
This does not identify the divided operator on the enlarged Hodge module. -/
theorem wittCharPArbitraryRelativeTensorShift_hodge_tmul_zero (j : (wittRestrictedIdeal p B (RingHom.ker g))) (q : Q) :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    wittCharPArbitraryRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft C g h2 P F0 (j ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] (q : P)) = 0 := by
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  rw [wittCharPArbitraryRelativeTensorShift_tmul,
    wittCharPOriginal_hodgeFrobeniusRelation p A k ρA hA N hN P Q D F0 hact q,
    ← TensorProduct.smul_tmul]
  have hz : (p : (wittCharPRestrictedSubring p A k ρA hA N hN)) • (wittCharPArbitraryRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft C g h2) j = 0 :=
    wittSquareZeroRelative_p_smul_tailScalar_zero p B C g h2 (wittCharPRestrictedSubring p A k ρA hA N hN) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) (wittCharPRestrictedFrobenius p A k ρA hA N hN)
      (wittCharPRelativeTail_scalar_compatibility p A k B l ρA hA ρB hB N M hN hM f t hft) j
  rw [hz, zero_tmul]

end VasiuICM

set_option pp.universes true in
#check @VasiuICM.wittCharPArbitraryRelativeTensorShift_hodge_tmul_zero
#print axioms VasiuICM.wittCharPArbitraryRelativeTensorShift_hodge_tmul_zero
