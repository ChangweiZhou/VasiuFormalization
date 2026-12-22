import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius

/-! The native zero-head quotient of the canonical characteristic-p restricted Witt ring. -/
noncomputable section
universe uA uK
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "δ" => wittCharPResidueSection p A k ρ hρ N hN
local notation "I" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)

theorem wittCharPResidueSection_head (x : WittVector p k) :
    ρ ((δ x).coeff 0) = x.coeff 0 := by
  have he := congrArg (fun w : WittVector p k => w.coeff 0)
    (RingHom.congr_fun (wittCharPResidueSection_splitting p A k ρ hρ N hN) x)
  simpa only [RingHom.comp_apply, RingHom.id_apply, WittVector.map_coeff] using! he

/-- A literal head lift; no coefficient-ring section of A is assumed. -/
def wittCharPRestrictedHeadLift (a : A) : B :=
  ⟨δ (WittVector.teichmuller p (ρ a)) +
    WittVector.teichmuller p (a - (δ (WittVector.teichmuller p (ρ a))).coeff 0), by
    refine ⟨WittVector.teichmuller p (ρ a), ?_⟩
    rw [add_sub_cancel_left]
    apply wittIdealRestricted_teichmuller
    change ρ (a - (δ (WittVector.teichmuller p (ρ a))).coeff 0) = 0
    rw [map_sub, wittCharPResidueSection_head, WittVector.teichmuller_coeff_zero, sub_self]⟩

theorem wittCharPRestrictedHeadLift_coe (a : A) :
    (wittCharPRestrictedHeadLift p A k ρ hρ N hN a : WittVector p A) =
      δ (WittVector.teichmuller p (ρ a)) +
        WittVector.teichmuller p (a - (δ (WittVector.teichmuller p (ρ a))).coeff 0) := rfl

theorem wittCharPRestrictedHeadLift_head (a : A) :
    wittCharPRestrictedConstantCoeff p A k ρ hρ N hN
      (wittCharPRestrictedHeadLift p A k ρ hρ N hN a) = a := by
  change (WittVector.constantCoeff : WittVector p A →+* A)
      (δ (WittVector.teichmuller p (ρ a)) +
        WittVector.teichmuller p (a - (δ (WittVector.teichmuller p (ρ a))).coeff 0)) = a
  rw [map_add]
  change (δ (WittVector.teichmuller p (ρ a))).coeff 0 +
    (WittVector.teichmuller p (a - (δ (WittVector.teichmuller p (ρ a))).coeff 0)).coeff 0 = a
  rw [WittVector.teichmuller_coeff_zero]
  ring

theorem wittCharPRestrictedConstantCoeff_surjective :
    Function.Surjective (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN) := by
  intro a
  exact ⟨wittCharPRestrictedHeadLift p A k ρ hρ N hN a,
    wittCharPRestrictedHeadLift_head p A k ρ hρ N hN a⟩

def wittCharPRestrictedQuotientEquiv : B ⧸ I ≃+* A :=
  (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN).quotientKerEquivOfSurjective
    (wittCharPRestrictedConstantCoeff_surjective p A k ρ hρ N hN)

theorem wittCharPRestrictedQuotientEquiv_mk (w : B) :
    wittCharPRestrictedQuotientEquiv p A k ρ hρ N hN (Ideal.Quotient.mk I w) =
      wittCharPRestrictedConstantCoeff p A k ρ hρ N hN w := rfl

theorem wittCharPRestrictedQuotientEquiv_symm (a : A) :
    (wittCharPRestrictedQuotientEquiv p A k ρ hρ N hN).symm a =
      Ideal.Quotient.mk I (wittCharPRestrictedHeadLift p A k ρ hρ N hN a) := by
  apply (wittCharPRestrictedQuotientEquiv p A k ρ hρ N hN).injective
  rw [RingEquiv.apply_symm_apply, wittCharPRestrictedQuotientEquiv_mk,
    wittCharPRestrictedHeadLift_head]
end VasiuICM
