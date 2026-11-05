import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittCharPOriginal_hodgeFrobeniusRelation"

noncomputable section
namespace VasiuICM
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

/-- The weak-window ideal-action axiom itself implies F=pD on Q. -/
theorem wittCharPOriginal_hodgeFrobeniusRelation (q : Q) :
    F (q : P) = (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • D q := by
  let a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) := wittCharPRestrictedVElement p A k ρ hρ n hn 1
  have hd : (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a = 1 := wittCharPRestrictedDividedFrobenius_VOne p A k ρ hρ n hn
  have hs : (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (a : (wittCharPRestrictedSubring p A k ρ hρ n hn)) = (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) := by
    rw [wittCharPRestrictedDividedFrobenius_relation, hd, mul_one]
  have he := hact a (q : P) ((a : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • q) rfl
  rw [D.map_smulₛₗ, hd, one_smul, hs] at he
  exact he.symm

end VasiuICM

set_option pp.universes true in
#check @VasiuICM.wittCharPOriginal_hodgeFrobeniusRelation
#print axioms VasiuICM.wittCharPOriginal_hodgeFrobeniusRelation
