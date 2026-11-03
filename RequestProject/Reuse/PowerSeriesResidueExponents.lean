import Mathlib.RingTheory.MvPowerSeries.Expand

noncomputable section
namespace VasiuICM
variable (d p : ℕ) (hp : 0 < p)

def residueExponent (r : Fin d → Fin p) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (r i).val

def exponentQuotient (n : Fin d →₀ ℕ) : Fin d →₀ ℕ :=
  n.mapRange (fun a => a / p) (Nat.zero_div p)

def exponentResidue (n : Fin d →₀ ℕ) : Fin d → Fin p :=
  fun i => ⟨n i % p, Nat.mod_lt _ hp⟩

theorem exponent_split (n : Fin d →₀ ℕ) :
    p • exponentQuotient d p n + residueExponent d p (exponentResidue d p hp n) = n := by
  ext i
  simpa [exponentQuotient, residueExponent, exponentResidue, Finsupp.smul_apply, smul_eq_mul]
    using Nat.div_add_mod (n i) p

theorem exponentResidue_encode (n : Fin d →₀ ℕ) (r : Fin d → Fin p) :
    exponentResidue d p hp (p • n + residueExponent d p r) = r := by
  funext i
  apply Fin.ext
  simp [exponentResidue, residueExponent, Finsupp.smul_apply, smul_eq_mul,
    Nat.add_mod, Nat.mod_eq_of_lt (r i).isLt]

include hp in
theorem exponentQuotient_encode (n : Fin d →₀ ℕ) (r : Fin d → Fin p) :
    exponentQuotient d p (p • n + residueExponent d p r) = n := by
  ext i
  change (p * n i + (r i).val) / p = n i
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (r i).isLt, Nat.add_zero]

end VasiuICM
#print axioms VasiuICM.exponent_split
#print axioms VasiuICM.exponentResidue_encode
#print axioms VasiuICM.exponentQuotient_encode
