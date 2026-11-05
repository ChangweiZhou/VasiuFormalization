import RequestProject.Reuse.WittCharPRestrictedRelativeKernel
noncomputable section
namespace VasiuICM
universe uA uK uB uL uR
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (R : Type uR) [CommRing R] (s : R →+* (wittCharPRestrictedSubring p A k ρA hA N hN))

/-- The literal relative kernel comparison is linear for the native scalar action through s. -/
def wittCharPRestrictedRelativeKernelLinearEquiv :
    letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) s;
    letI := Module.compHom (wittRestrictedIdeal p A (RingHom.ker f)) (((wittCharPRestrictedSubring p A k ρA hA N hN).subtype).comp s);
    (RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) ≃ₗ[R] (wittRestrictedIdeal p A (RingHom.ker f)) := by
  letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) s
  letI := Module.compHom (wittRestrictedIdeal p A (RingHom.ker f)) (((wittCharPRestrictedSubring p A k ρA hA N hN).subtype).comp s)
  exact { wittCharPRestrictedRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft with
    map_smul' := by
      intro r z
      apply Subtype.ext
      rfl }

/-- Forward comparison preserves the underlying Witt vector. -/
theorem wittCharPRestrictedRelativeKernelLinearEquiv_coe (z : (RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))) :
    letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) s;
    letI := Module.compHom (wittRestrictedIdeal p A (RingHom.ker f)) (((wittCharPRestrictedSubring p A k ρA hA N hN).subtype).comp s);
    (wittCharPRestrictedRelativeKernelLinearEquiv p A k B l ρA hA ρB hB N M hN hM f t hft R s z : WittVector p A) = ((z : (wittCharPRestrictedSubring p A k ρA hA N hN)) : WittVector p A) := rfl

/-- Reverse comparison preserves the underlying Witt vector. -/
theorem wittCharPRestrictedRelativeKernelLinearEquiv_symm_coe (z : (wittRestrictedIdeal p A (RingHom.ker f))) :
    letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)) s;
    letI := Module.compHom (wittRestrictedIdeal p A (RingHom.ker f)) (((wittCharPRestrictedSubring p A k ρA hA N hN).subtype).comp s);
    ((((wittCharPRestrictedRelativeKernelLinearEquiv p A k B l ρA hA ρB hB N M hN hM f t hft R s).symm z) : (wittCharPRestrictedSubring p A k ρA hA N hN)) : WittVector p A) = z := rfl

end VasiuICM
