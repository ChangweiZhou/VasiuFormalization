import RequestProject.Reuse.WittCharPRestrictedFrobeniusTestMap
noncomputable section
namespace VasiuICM
namespace WittCharPRestrictedFrobeniusTestMapOriginalConsumer
universe uA uK
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
omit [PerfectRing k p] in
theorem wittCharPFrobenius_residue_square_originalType :
    ρ.comp (_root_.frobenius A p) = (_root_.frobenius k p).comp ρ := by
  exact VasiuICM.wittCharPFrobenius_residue_square p A k ρ

theorem wittCharPRestrictedMap_frobenius_eq_originalType :
    (wittCharPRestrictedMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) = (wittCharPRestrictedFrobenius p A k ρ hρ n hn) := by
  exact VasiuICM.wittCharPRestrictedMap_frobenius_eq p A k ρ hρ n hn

theorem wittCharPRestrictedFrobeniusIdealMap_coe_originalType :
    ∀ z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)), ((wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) z : (wittCharPRestrictedSubring p A k ρ hρ n hn)) = (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (z : (wittCharPRestrictedSubring p A k ρ hρ n hn)) := by
  exact VasiuICM.wittCharPRestrictedFrobeniusIdealMap_coe p A k ρ hρ n hn

theorem wittCharPRestrictedFrobenius_divided_originalType :
    ∀ z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)), (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) z) = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) z) := by
  exact VasiuICM.wittCharPRestrictedFrobenius_divided p A k ρ hρ n hn

end WittCharPRestrictedFrobeniusTestMapOriginalConsumer
end VasiuICM
