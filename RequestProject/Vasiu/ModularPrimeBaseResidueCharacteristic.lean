import RequestProject.Vasiu.StandardModularReflexPrimeBase
import Lean.Elab.Tactic.Omega

/-! The actual modular arithmetic base at p≥5 excludes residue characteristics
2 and 3. This uses its proved localization equivalence, not a supplied field
characteristic assumption. No good-reduction theorem is asserted. -/
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularIntegralComponentBase

 theorem modularBase_natCast_isUnit (p : ℕ) (hp : p.Prime)
    (n : ℕ) (hn : 0 < n) (hnp : n < p) :
    IsUnit (n : (basePrime p hp).localRing) := by
  have hm : (n : ℤ) ∈ intPrimeCompl p hp := by
    change ¬ (p : ℤ) ∣ (n : ℤ)
    intro hd
    exact Nat.not_dvd_of_pos_of_lt hn hnp (by exact_mod_cast hd)
  have hu := IsLocalization.map_units (IntLocalizedAt p hp) ⟨(n : ℤ), hm⟩
  have h := hu.map (modularBasePrimeRingEquiv p hp).symm.toMonoidHom
  simpa using! h

 theorem modularBase_field_two_three_ne_zero (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    {F : Type*} [Field F] (f : (basePrime p hp).localRing →+* F) :
    (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 := by
  constructor
  · have h := (modularBase_natCast_isUnit p hp 2 (by omega) (by omega)).map f.toMonoidHom
    have hn : f ((2 : ℕ) : (basePrime p hp).localRing) ≠ 0 := h.ne_zero
    exact fun hz => hn ((map_natCast f 2).trans hz)
  · have h := (modularBase_natCast_isUnit p hp 3 (by omega) (by omega)).map f.toMonoidHom
    have hn : f ((3 : ℕ) : (basePrime p hp).localRing) ≠ 0 := h.ne_zero
    exact fun hz => hn ((map_natCast f 3).trans hz)

#print axioms modularBase_natCast_isUnit
#print axioms modularBase_field_two_three_ne_zero
end VasiuICM
