import RequestProject.Reuse.WittCharPResidueSectionNaturality
import RequestProject.Reuse.WittSectionRestrictedSubring
import RequestProject.Reuse.WittRestrictedNilpotentIdeal
import RequestProject.Reuse.WittRestrictedIdealMap

/-! Restricted Witt rings and literal map restrictions from constructed characteristic-p residue sections. -/
noncomputable section
universe uA uB uK uL
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]

/-- The section is produced from the nilpotent residue kernel, rather than supplied as data. -/
def wittCharPRestrictedSubring (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) : Subring (WittVector p A) :=
  wittSectionRestrictedSubring p A k ρ (wittCharPResidueSection p A k ρ hρ N hN)

/-- The canonical residue difference has finite support exactly on the constructed restricted ring. -/
theorem wittCharPRestrictedSubring_mem_iff
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥) (w : WittVector p A) :
    w ∈ wittCharPRestrictedSubring p A k ρ hρ N hN ↔
      ∃ M : ℕ, ∀ i ≥ M,
        (w - wittCharPResidueSection p A k ρ hρ N hN (WittVector.map ρ w)).coeff i = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    have he := wittSectionRestricted_witness p A k ρ
      (wittCharPResidueSection p A k ρ hρ N hN)
      (wittCharPResidueSection_splitting p A k ρ hρ N hN) w a ha
    rw [he]
    exact wittRestrictedIdeal_nilpotent_finite_support p A (RingHom.ker ρ) N hN _ ha
  · intro ht
    refine ⟨WittVector.map ρ w, ?_⟩
    apply wittRestrictedIdeal_mem_of_finite_support p A (RingHom.ker ρ)
    · have hz : WittVector.map ρ
          (w - wittCharPResidueSection p A k ρ hρ N hN (WittVector.map ρ w)) = 0 := by
        rw [map_sub]
        have hs := RingHom.congr_fun
          (wittCharPResidueSection_splitting p A k ρ hρ N hN) (WittVector.map ρ w)
        change WittVector.map ρ
          (wittCharPResidueSection p A k ρ hρ N hN (WittVector.map ρ w)) = WittVector.map ρ w at hs
        rw [hs, sub_self]
      intro i
      change ρ ((w - wittCharPResidueSection p A k ρ hρ N hN (WittVector.map ρ w)).coeff i) = 0
      have hc := congrArg (fun z : WittVector p k => z.coeff i) hz
      simpa only [WittVector.map_coeff, WittVector.zero_coeff] using! hc
    · exact ht

variable (B : Type uB) [CommRing B] [CharP B p]
variable (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]

/-- The genuine residue square and derived section naturality preserve restricted Witt membership. -/
theorem wittCharPRestrictedSubring_map_mem
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
    (w : WittVector p A) (hw : w ∈ wittCharPRestrictedSubring p A k ρA hA N hN) :
    WittVector.map f w ∈ wittCharPRestrictedSubring p B l ρB hB M hM := by
  have hker : Ideal.map f (RingHom.ker ρA) ≤ RingHom.ker ρB := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change ρB (f a) = 0
    have he := RingHom.congr_fun hft a
    change ρB (f a) = t (ρA a) at he
    rw [he, show ρA a = 0 from ha, map_zero]
  obtain ⟨a, ha⟩ := hw
  refine ⟨WittVector.map t a, ?_⟩
  have hs := RingHom.congr_fun
    (wittCharPResidueSection_naturality p A B k l ρA hA ρB hB N M hN hM f t hft) a
  change WittVector.map f (wittCharPResidueSection p A k ρA hA N hN a) =
    wittCharPResidueSection p B l ρB hB M hM (WittVector.map t a) at hs
  rw [← hs, ← map_sub]
  exact wittRestrictedIdeal_map p A B f (RingHom.ker ρA) (RingHom.ker ρB) hker _ ha

/-- Restrict the original Witt ring map, with no new action or arbitrary section choice. -/
def wittCharPRestrictedMap
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA) :
    wittCharPRestrictedSubring p A k ρA hA N hN →+*
      wittCharPRestrictedSubring p B l ρB hB M hM :=
  ((WittVector.map f).comp (wittCharPRestrictedSubring p A k ρA hA N hN).subtype).codRestrict
    (wittCharPRestrictedSubring p B l ρB hB M hM)
    (fun w => wittCharPRestrictedSubring_map_mem p A k B l
      ρA hA ρB hB N M hN hM f t hft w w.property)

/-- The restricted map has the literal original Witt-map readback. -/
theorem wittCharPRestrictedMap_coe
    (ρA : A →+* k) (hA : Function.Surjective ρA)
    (ρB : B →+* l) (hB : Function.Surjective ρB)
    (N M : ℕ) (hN : (RingHom.ker ρA) ^ N = ⊥) (hM : (RingHom.ker ρB) ^ M = ⊥)
    (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
    (w : wittCharPRestrictedSubring p A k ρA hA N hN) :
    (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft w : WittVector p B) =
      WittVector.map f (w : WittVector p A) := rfl
end VasiuICM
