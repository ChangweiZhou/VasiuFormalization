import RequestProject.Reuse.WittCharPRestrictedDividedNaturality
noncomputable section
namespace VasiuICM
universe uA uK
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
omit [PerfectRing k p] in
theorem wittCharPFrobenius_residue_square :
    ρ.comp (_root_.frobenius A p) = (_root_.frobenius k p).comp ρ := by
  ext x
  change ρ (x^p) = (ρ x)^p
  exact map_pow ρ x p

theorem wittCharPRestrictedMap_frobenius_eq :
    (wittCharPRestrictedMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) = (wittCharPRestrictedFrobenius p A k ρ hρ n hn) := by
  apply RingHom.ext
  intro w
  apply Subtype.ext
  change WittVector.map (_root_.frobenius A p) (w : WittVector p A) =
    WittVector.frobenius (w : WittVector p A)
  rw [WittVector.frobenius_eq_map_frobenius]

theorem wittCharPRestrictedFrobeniusIdealMap_coe :
    ∀ z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)), ((wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) z : (wittCharPRestrictedSubring p A k ρ hρ n hn)) = (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (z : (wittCharPRestrictedSubring p A k ρ hρ n hn)) := by
  intro z
  change (wittCharPRestrictedMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) (z : (wittCharPRestrictedSubring p A k ρ hρ n hn)) = (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (z : (wittCharPRestrictedSubring p A k ρ hρ n hn))
  rw [wittCharPRestrictedMap_frobenius_eq]

theorem wittCharPRestrictedFrobenius_divided :
    ∀ z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)), (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) z) = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) z) := by
  intro z
  have h := wittCharPRestrictedMap_divided p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ) z
  exact (RingHom.congr_fun (wittCharPRestrictedMap_frobenius_eq p A k ρ hρ n hn) ((wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) z)).symm.trans h

end VasiuICM
