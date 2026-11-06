import RequestProject.Reuse.WittCharPRestrictedPTorsionZeroHead
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def consume_wittCharPRestricted_pTorsion_mul_zeroHead (a b : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (ha : (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) * a = 0)
    (hb : b ∈ RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) : a * b = 0 := wittCharPRestricted_pTorsion_mul_zeroHead p A k ρ hρ n hn a b ha hb

end VasiuICM
