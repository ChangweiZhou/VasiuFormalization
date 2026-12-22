import RequestProject.Reuse.WittCharPRestrictedSubring
import RequestProject.Reuse.WittRestrictedShiftFrobenius

/-! Native Frobenius and Verschiebung on constructed characteristic-p restricted Witt rings. -/
noncomputable section
universe uA uB uK uL
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]

/-- The constructed section commutes with Verschiebung in characteristic p, including p = 2. -/
theorem wittCharPResidueSection_verschiebung
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (x : WittVector p k) :
    wittCharPResidueSection p A k ρ hρ N hN (WittVector.verschiebung x) =
      WittVector.verschiebung (wittCharPResidueSection p A k ρ hρ N hN x) := by
  let e := WittVector.frobeniusEquiv p k
  obtain ⟨w, hw⟩ := (WittVector.map_surjective ρ hρ) ((e ^ N).symm x)
  have hx : (e ^ N) (WittVector.map ρ w) = x := by
    rw [hw, RingEquiv.apply_symm_apply]
  have he : WittVector.verschiebung ((e ^ N) (WittVector.map ρ w)) =
      (e ^ N) (WittVector.verschiebung (WittVector.map ρ w)) := by
    simpa only [RingAut.coe_pow] using!
      ((WittVector.verschiebung_frobenius_comm (p := p) (R := k)).iterate_right N
        (WittVector.map ρ w))
  rw [← hx, he, ← WittVector.map_verschiebung,
    wittCharPResidueSection_lift, wittCharPResidueSection_lift]
  simpa only [RingHom.coe_pow] using!
    ((WittVector.verschiebung_frobenius_comm (p := p) (R := A)).iterate_right N w).symm

/-- Frobenius stability uses characteristic-p coefficients, without an impossible p-regularity premise. -/
theorem wittCharPRestrictedSubring_frobenius_mem
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A)
    (hw : w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN) :
    WittVector.frobenius w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN := by
  obtain ⟨a, ha⟩ := hw
  refine ⟨WittVector.frobenius a, ?_⟩
  rw [wittCharPResidueSection_frobenius, ← map_sub]
  constructor
  · intro i
    rw [WittVector.coeff_frobenius_charP]
    exact (RingHom.ker ρ).pow_mem_of_mem (ha.1 i) p (Fact.out : Nat.Prime p).pos
  · intro L
    obtain ⟨M, hM⟩ := ha.2 L
    refine ⟨M, ?_⟩
    intro i hi
    rw [WittVector.coeff_frobenius_charP]
    exact ((RingHom.ker ρ) ^ L).pow_mem_of_mem (hM i hi) p (Fact.out : Nat.Prime p).pos

/-- Verschiebung stability uses the actual section identity and the existing restricted ideal theorem. -/
theorem wittCharPRestrictedSubring_verschiebung_mem
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A)
    (hw : w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN) :
    WittVector.verschiebung w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN := by
  obtain ⟨a, ha⟩ := hw
  refine ⟨WittVector.verschiebung a, ?_⟩
  rw [wittCharPResidueSection_verschiebung, ← map_sub]
  exact wittIdealRestricted_verschiebung p A (RingHom.ker ρ) _ ha

/-- The ring Frobenius is the restriction of the original Witt Frobenius. -/
def wittCharPRestrictedFrobenius
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    wittCharPRestrictedSubring p A k ρ hρ N hN →+* wittCharPRestrictedSubring p A k ρ hρ N hN :=
  ((WittVector.frobenius (p := p) (R := A)).comp
    (wittCharPRestrictedSubring p A k ρ hρ N hN).subtype).codRestrict
      (wittCharPRestrictedSubring p A k ρ hρ N hN)
      (fun w => wittCharPRestrictedSubring_frobenius_mem p A k ρ hρ N hN w w.property)

/-- The additive Verschiebung is the restriction of the original Witt shift. -/
def wittCharPRestrictedVerschiebung
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) :
    wittCharPRestrictedSubring p A k ρ hρ N hN →+ wittCharPRestrictedSubring p A k ρ hρ N hN where
  toFun w := ⟨WittVector.verschiebung (w : WittVector p A),
    wittCharPRestrictedSubring_verschiebung_mem p A k ρ hρ N hN w w.property⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _

theorem wittCharPRestrictedFrobenius_coe
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (w : wittCharPRestrictedSubring p A k ρ hρ N hN) :
    (wittCharPRestrictedFrobenius p A k ρ hρ N hN w : WittVector p A) =
      WittVector.frobenius (w : WittVector p A) := rfl

theorem wittCharPRestrictedVerschiebung_coe
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (w : wittCharPRestrictedSubring p A k ρ hρ N hN) :
    (wittCharPRestrictedVerschiebung p A k ρ hρ N hN w : WittVector p A) =
      WittVector.verschiebung (w : WittVector p A) := rfl

/-- Both native composites are multiplication by p on the same restricted ring. -/
theorem wittCharPRestricted_frobenius_verschiebung
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
    (w : wittCharPRestrictedSubring p A k ρ hρ N hN) :
    wittCharPRestrictedFrobenius p A k ρ hρ N hN
        (wittCharPRestrictedVerschiebung p A k ρ hρ N hN w) = w * p ∧
      wittCharPRestrictedVerschiebung p A k ρ hρ N hN
        (wittCharPRestrictedFrobenius p A k ρ hρ N hN w) = w * p := by
  constructor
  · apply Subtype.ext
    exact WittVector.frobenius_verschiebung (w : WittVector p A)
  · apply Subtype.ext
    exact WittVector.verschiebung_frobenius (w : WittVector p A)

variable (B : Type uB) [CommRing B] [CharP B p]
variable (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]

/-- The actual restricted test-algebra map intertwines both native operators. -/
theorem wittCharPRestrictedMap_operators
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
    (w : wittCharPRestrictedSubring p A k ρA hA N hN) :
    wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft
        (wittCharPRestrictedFrobenius p A k ρA hA N hN w) =
      wittCharPRestrictedFrobenius p B l ρB hB M hM
        (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft w) ∧
    wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft
        (wittCharPRestrictedVerschiebung p A k ρA hA N hN w) =
      wittCharPRestrictedVerschiebung p B l ρB hB M hM
        (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft w) := by
  constructor
  · apply Subtype.ext
    change WittVector.map f (WittVector.frobenius (w : WittVector p A)) =
      WittVector.frobenius (WittVector.map f (w : WittVector p A))
    apply WittVector.ext
    intro i
    simp only [WittVector.map_coeff, WittVector.coeff_frobenius_charP, map_pow]
  · apply Subtype.ext
    exact WittVector.map_verschiebung f (w : WittVector p A)
end VasiuICM
