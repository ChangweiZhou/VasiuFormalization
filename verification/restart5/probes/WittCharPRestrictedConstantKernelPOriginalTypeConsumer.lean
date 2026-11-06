import RequestProject.Reuse.WittCharPRestrictedConstantKernelP
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def consume_wittCharPRestricted_p_mem_constantKernel :
  (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) ∈ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) := wittCharPRestricted_p_mem_constantKernel p A k ρ hρ n hn

def consume_wittCharPRestricted_constantKernel_sup_p :
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ⊔ Ideal.span ({(p : (wittCharPRestrictedSubring p A k ρ hρ n hn))} : Set (wittCharPRestrictedSubring p A k ρ hρ n hn)) = (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) := wittCharPRestricted_constantKernel_sup_p p A k ρ hρ n hn

end VasiuICM
