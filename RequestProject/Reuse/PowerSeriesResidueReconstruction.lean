import RequestProject.Reuse.PowerSeriesResidueCoefficients
import RequestProject.Reuse.PowerSeriesResidueSelector

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [CommRing k]

def powerSeriesResidueRecombine (v : (Fin d → Fin p) → MvPowerSeries (Fin d) k) :
    MvPowerSeries (Fin d) k :=
  ∑ r, monomial (residueExponent d p r) 1 * expand p (Nat.ne_of_gt hp) (v r)

theorem powerSeriesResidueRecombine_coeff
    (v : (Fin d → Fin p) → MvPowerSeries (Fin d) k)
    (r : Fin d → Fin p) (n : Fin d →₀ ℕ) :
    coeff (p • n + residueExponent d p r) (powerSeriesResidueRecombine d p hp k v) =
      coeff n (v r) := by
  classical
  simp only [powerSeriesResidueRecombine, map_sum, powerSeriesResidue_selector d p hp k]
  simp

theorem powerSeriesResidue_reconstruction (f : MvPowerSeries (Fin d) k) :
    powerSeriesResidueRecombine d p hp k (fun r => powerSeriesResidueComponent d p k r f) = f := by
  ext n
  have h := powerSeriesResidueRecombine_coeff d p hp k
    (fun r => powerSeriesResidueComponent d p k r f)
    (exponentResidue d p hp n) (exponentQuotient d p n)
  simpa only [exponent_split, powerSeriesResidueComponent, coeff_apply] using! h

theorem powerSeriesResidueRecombine_injective :
    Function.Injective (powerSeriesResidueRecombine d p hp k) := by
  intro v w hvw
  funext r
  ext n
  have h := congrArg (coeff (p • n + residueExponent d p r)) hvw
  simpa only [powerSeriesResidueRecombine_coeff] using! h

theorem powerSeriesResidue_existsUnique (f : MvPowerSeries (Fin d) k) :
    ∃! v : (Fin d → Fin p) → MvPowerSeries (Fin d) k,
      powerSeriesResidueRecombine d p hp k v = f := by
  refine ⟨fun r => powerSeriesResidueComponent d p k r f,
    powerSeriesResidue_reconstruction d p hp k f, ?_⟩
  intro v hv
  apply powerSeriesResidueRecombine_injective d p hp k
  exact hv.trans (powerSeriesResidue_reconstruction d p hp k f).symm
end VasiuICM
#print axioms VasiuICM.powerSeriesResidueRecombine_coeff
#print axioms VasiuICM.powerSeriesResidue_reconstruction
#print axioms VasiuICM.powerSeriesResidueRecombine_injective
#print axioms VasiuICM.powerSeriesResidue_existsUnique
