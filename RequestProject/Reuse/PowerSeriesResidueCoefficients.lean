import RequestProject.Reuse.PowerSeriesResidueExponents

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [CommRing k]

/-- Coefficients in one exponent residue class; no perfectness is needed yet. -/
def powerSeriesResidueComponent (r : Fin d → Fin p) (f : MvPowerSeries (Fin d) k) :
    MvPowerSeries (Fin d) k :=
  fun n => coeff (p • n + residueExponent d p r) f

/-- Finite residue-class coefficient decomposition. Later reconstruction identifies it with monomial times expansion. -/
def powerSeriesResidueLinearEquiv :
    MvPowerSeries (Fin d) k ≃ₗ[k] ((Fin d → Fin p) → MvPowerSeries (Fin d) k) where
  toFun f r := powerSeriesResidueComponent d p k r f
  invFun v n := coeff (exponentQuotient d p n) (v (exponentResidue d p hp n))
  left_inv f := by
    ext n
    change coeff (p • exponentQuotient d p n +
      residueExponent d p (exponentResidue d p hp n)) f = coeff n f
    rw [exponent_split]
  right_inv v := by
    funext r
    ext n
    change coeff (exponentQuotient d p (p • n + residueExponent d p r))
      (v (exponentResidue d p hp (p • n + residueExponent d p r))) = coeff n (v r)
    rw [exponentQuotient_encode d p hp, exponentResidue_encode]
  map_add' f g := by
    funext r
    ext n
    exact map_add (coeff (p • n + residueExponent d p r)) f g
  map_smul' a f := by
    funext r
    ext n
    exact map_smul (coeff (p • n + residueExponent d p r)) a f

theorem powerSeriesResidueLinearEquiv_apply (f : MvPowerSeries (Fin d) k)
    (r : Fin d → Fin p) (n : Fin d →₀ ℕ) :
    coeff n (powerSeriesResidueLinearEquiv d p hp k f r) =
      coeff (p • n + residueExponent d p r) f := rfl
end VasiuICM
#print axioms VasiuICM.powerSeriesResidueLinearEquiv
#print axioms VasiuICM.powerSeriesResidueLinearEquiv_apply
