import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
theorem wittCharPRestrictedConstantKernel_le_comap_frobenius_p :
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ideal.comap (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (Ideal.span ({(p : (wittCharPRestrictedSubring p A k ρ hρ n hn))} : Set (wittCharPRestrictedSubring p A k ρ hρ n hn))) := by
  intro z hz
  change (wittCharPRestrictedFrobenius p A k ρ hρ n hn) z ∈ (Ideal.span ({(p : (wittCharPRestrictedSubring p A k ρ hρ n hn))} : Set (wittCharPRestrictedSubring p A k ρ hρ n hn)))
  rw [show (wittCharPRestrictedFrobenius p A k ρ hρ n hn) z = (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) * (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) ⟨z,hz⟩ from
    wittCharPRestrictedDividedFrobenius_relation p A k ρ hρ n hn ⟨z,hz⟩]
  exact (Ideal.span ({(p : (wittCharPRestrictedSubring p A k ρ hρ n hn))} : Set (wittCharPRestrictedSubring p A k ρ hρ n hn))).mul_mem_right ((wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) ⟨z,hz⟩) (Ideal.subset_span (Set.mem_singleton _))

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedConstantKernel_le_comap_frobenius_p
#print axioms VasiuICM.wittCharPRestrictedConstantKernel_le_comap_frobenius_p
