import RequestProject.Reuse.WittCharPRestrictedFrobeniusIdealP
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def consume_wittCharPRestrictedConstantKernel_le_comap_frobenius_p :
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ideal.comap (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (Ideal.span ({(p : (wittCharPRestrictedSubring p A k ρ hρ n hn))} : Set (wittCharPRestrictedSubring p A k ρ hρ n hn))) := wittCharPRestrictedConstantKernel_le_comap_frobenius_p p A k ρ hρ n hn

end VasiuICM
