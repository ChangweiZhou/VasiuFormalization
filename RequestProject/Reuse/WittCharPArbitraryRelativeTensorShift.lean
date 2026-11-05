import RequestProject.Reuse.WittCharPArbitraryRelativeTail
import RequestProject.Reuse.TensorSemilinearElementwiseNilpotent
noncomputable section
namespace VasiuICM
universe uA uK uB uL uP uC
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

/-- Actual relative square-zero coefficient shift tensored with the original Frobenius. -/
def wittCharPArbitraryRelativeTensorShift :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    (wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] (wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P := by
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  exact tensorSemilinearOperator (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedFrobenius p A k ρA hA N hN) (wittRestrictedIdeal p B (RingHom.ker g)) P (wittCharPArbitraryRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft C g h2) F0

theorem wittCharPArbitraryRelativeTensorShift_tmul (j : (wittRestrictedIdeal p B (RingHom.ker g))) (x : P) :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    wittCharPArbitraryRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft C g h2 P F0 (j ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x) =
      (wittCharPArbitraryRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft C g h2) j ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] F0 x := rfl

/-- Nilpotence is elementwise and does not assume a common bound. -/
theorem wittCharPArbitraryRelativeTensorShift_locally_nilpotent :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    ∀ z : (wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P, ∃ n : ℕ, (wittCharPArbitraryRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft C g h2 P F0)^[n] z = 0 := by
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  exact tensorSemilinearOperator_elementwiseNilpotent (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedFrobenius p A k ρA hA N hN) (wittRestrictedIdeal p B (RingHom.ker g)) P (wittCharPArbitraryRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft C g h2) F0 (wittCharPArbitraryRelativeTail_locally_nilpotent p A k B l ρA hA ρB hB N M hN hM f t hft C g h2)

/-- This correction belongs to the constructed shift; agreement with divided D is separate. -/
theorem wittCharPArbitraryRelativeTensorShift_correction_bijective :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    Function.Bijective (additiveCorrection ((wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P)
      (wittCharPArbitraryRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft C g h2 P F0).toAddMonoidHom) := by
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  exact tensorSemilinearOperator_correction_bijective (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedFrobenius p A k ρA hA N hN) (wittRestrictedIdeal p B (RingHom.ker g)) P (wittCharPArbitraryRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft C g h2) F0 (wittCharPArbitraryRelativeTail_locally_nilpotent p A k B l ρA hA ρB hB N M hN hM f t hft C g h2)

end VasiuICM
