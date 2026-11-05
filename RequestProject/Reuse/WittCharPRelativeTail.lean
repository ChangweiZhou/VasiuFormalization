import RequestProject.Reuse.WittRelativeRestrictedTail
import RequestProject.Reuse.WittCharPRestrictedDividedNaturality
noncomputable section
namespace VasiuICM
universe uA uK uB uL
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


/-- The actual restricted coefficient map commutes with the full Witt Frobenius. -/
theorem wittCharPRelativeTail_scalar_compatibility (a : (wittCharPRestrictedSubring p A k ρA hA N hN)) :
    (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) ((wittCharPRestrictedFrobenius p A k ρA hA N hN) a) = WittVector.frobenius ((((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) a) := by
  exact congrArg (fun z : (wittCharPRestrictedSubring p B l ρB hB M hM) => (z : WittVector p B))
    (wittCharPRestrictedMap_operators p A k B l ρA hA ρB hB N M hN hM f t hft a).1

/-- Actual finite-support relative tail, semilinear for the original restricted source Frobenius. -/
def wittCharPRelativeTail :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    (wittRestrictedIdeal p B (RingHom.ker g)) →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] (wittRestrictedIdeal p B (RingHom.ker g)) :=
  wittRelativeRestrictedTailScalar p B A g h2 (wittCharPRestrictedSubring p A k ρA hA N hN) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) (wittCharPRestrictedFrobenius p A k ρA hA N hN) (wittCharPRelativeTail_scalar_compatibility p A k B l ρA hA ρB hB N M hN hM f t hft)

theorem wittCharPRelativeTail_coeff (j : (wittRestrictedIdeal p B (RingHom.ker g))) (n : ℕ) :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    (wittCharPRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft g h2 j : WittVector p B).coeff n = (j : WittVector p B).coeff (n+1) := rfl

theorem wittCharPRelativeTail_locally_nilpotent (j : (wittRestrictedIdeal p B (RingHom.ker g))) :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    ∃ n : ℕ, ((wittCharPRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft g h2)^[n]) j = 0 := by
  exact wittRelativeRestrictedTailScalar_locally_nilpotent p B A g h2 (wittCharPRestrictedSubring p A k ρA hA N hN) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) (wittCharPRestrictedFrobenius p A k ρA hA N hN) (wittCharPRelativeTail_scalar_compatibility p A k B l ρA hA ρB hB N M hN hM f t hft) j

/-- Tail equals the native divided Frobenius only on an actual zero-head ideal element. -/
theorem wittCharPRelativeTail_divided_readback (j : (wittRestrictedIdeal p B (RingHom.ker g)))
    (z : RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM))
    (hz : ((z : (wittCharPRestrictedSubring p B l ρB hB M hM)) : WittVector p B) = (j : WittVector p B)) :
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    (wittCharPRestrictedDividedFrobenius p B l ρB hB M hM z : WittVector p B) =
      (wittCharPRelativeTail p A k B l ρA hA ρB hB N M hN hM f t hft g h2 j : WittVector p B) := by
  apply WittVector.ext
  intro n
  change ((z : (wittCharPRestrictedSubring p B l ρB hB M hM)) : WittVector p B).coeff (n+1) = (j : WittVector p B).coeff (n+1)
  rw [hz]

end VasiuICM
