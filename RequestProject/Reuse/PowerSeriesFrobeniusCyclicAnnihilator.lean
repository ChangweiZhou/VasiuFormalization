import RequestProject.Reuse.FlatCyclicAnnihilator
import RequestProject.Reuse.PowerSeriesFrobeniusFlat

noncomputable section
namespace VasiuICM
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [CommRing k] [ExpChar k p] [PerfectRing k p]
variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin d) k) M]

/-- The flat cyclic-annihilator certificate at the actual Frobenius algebra.
The inferred result retains the canonical target-ring tensor action and the original action on M. -/
def powerSeriesFrobenius_cyclicAnnihilator (c : M) :=
  letI := powerSeries_expChar d p k
  @flat_cyclicAnnihilator_map (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k)
    inferInstance inferInstance (frobenius (MvPowerSeries (Fin d) k) p).toAlgebra
    (powerSeriesFrobenius_ringHom_flat d p hp k) M inferInstance inferInstance c
end VasiuICM
#print axioms VasiuICM.powerSeriesFrobenius_cyclicAnnihilator
