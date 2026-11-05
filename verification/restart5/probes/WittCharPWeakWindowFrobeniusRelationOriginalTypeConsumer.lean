import RequestProject.Reuse.WittCharPWeakWindowFrobeniusRelation

set_option pp.universes true
noncomputable section
namespace WittCharPWeakWindowRelationOriginalConsumer
open VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P]
  [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q : P) = (a : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)

include hact

theorem consume_wittCharPOriginal_hodgeFrobeniusRelation (q : Q) :
    F (q : P) = (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • D q :=
  VasiuICM.wittCharPOriginal_hodgeFrobeniusRelation p A k ρ hρ n hn P Q D F hact q

end WittCharPWeakWindowRelationOriginalConsumer
