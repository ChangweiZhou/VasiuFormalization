import RequestProject.Reuse.WittCharPPTorsionZeroHead
import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
theorem wittCharPRestricted_pTorsion_mul_zeroHead (a b : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (ha : (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) * a = 0)
    (hb : b ∈ RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) : a * b = 0 := by
  apply Subtype.ext
  have ha' := congrArg (fun z : (wittCharPRestrictedSubring p A k ρ hρ n hn) => (z : WittVector p A)) ha
  change (p : WittVector p A) * (a : WittVector p A) = 0 at ha'
  change (a : WittVector p A) * (b : WittVector p A) = 0
  exact wittCharP_pTorsion_mul_zeroHead p A (a : WittVector p A) (b : WittVector p A) ha' hb
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestricted_pTorsion_mul_zeroHead
#print axioms VasiuICM.wittCharPRestricted_pTorsion_mul_zeroHead
