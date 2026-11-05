import RequestProject.Reuse.WittCharPRelativeTensorShift
noncomputable section
namespace VasiuICM
universe uA uK uB uL uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (g : B →+* A) (s : l →+* k) (hgs : ρA.comp g = s.comp ρB)
  (h2 : (RingHom.ker g)^2 = ⊥)


open TensorProduct
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (F0 : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)

def consumer_wittCharPRelativeTensorShift :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    (wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] (wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P := by
  exact wittCharPRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft g h2 P F0

theorem consumer_wittCharPRelativeTensorShift_tmul (j : (wittRestrictedIdeal p B (RingHom.ker g))) (x : P) :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    wittCharPRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft g h2 P F0 (j ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] x) =
      (wittCharPRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft g h2) j ⊗ₜ[(wittCharPRestrictedSubring p A k ρA hA N hN)] F0 x := by
  exact wittCharPRelativeTensorShift_tmul p A k B l ρA hA ρB hB N M hN hM f t hft g h2 P F0 j x

theorem consumer_wittCharPRelativeTensorShift_locally_nilpotent :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    ∀ z : (wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P, ∃ n : ℕ, (wittCharPRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft g h2 P F0)^[n] z = 0 := by
  exact wittCharPRelativeTensorShift_locally_nilpotent p A k B l ρA hA ρB hB N M hN hM f t hft g h2 P F0

theorem consumer_wittCharPRelativeTensorShift_correction_bijective :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    Function.Bijective (additiveCorrection ((wittRestrictedIdeal p B (RingHom.ker g)) ⊗[(wittCharPRestrictedSubring p A k ρA hA N hN)] P)
      (wittCharPRelativeTensorShift p A k B l ρA hA ρB hB N M hN hM f t hft g h2 P F0).toAddMonoidHom) := by
  exact wittCharPRelativeTensorShift_correction_bijective p A k B l ρA hA ρB hB N M hN hM f t hft g h2 P F0

end VasiuICM
