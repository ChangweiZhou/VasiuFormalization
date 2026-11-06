import RequestProject.Reuse.WittCharPRestrictedQuotient
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
theorem wittCharPRestricted_p_mem_constantKernel :
  (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) ∈ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) := by
  change (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) = 0
  rw [map_natCast, CharP.cast_eq_zero]

theorem wittCharPRestricted_constantKernel_sup_p :
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ⊔ Ideal.span ({(p : (wittCharPRestrictedSubring p A k ρ hρ n hn))} : Set (wittCharPRestrictedSubring p A k ρ hρ n hn)) = (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) := by
  apply sup_eq_left.mpr
  exact (Ideal.span_singleton_le_iff_mem _).mpr (wittCharPRestricted_p_mem_constantKernel p A k ρ hρ n hn)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestricted_p_mem_constantKernel
#print axioms VasiuICM.wittCharPRestricted_p_mem_constantKernel
#check @VasiuICM.wittCharPRestricted_constantKernel_sup_p
#print axioms VasiuICM.wittCharPRestricted_constantKernel_sup_p
