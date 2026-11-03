import RequestProject.Reuse.PowerSeriesFrobeniusBasis
import Mathlib.RingTheory.RingHom.Flat

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [CommRing k] [ExpChar k p] [PerfectRing k p]

include hp in
theorem powerSeriesFrobenius_module_flat :
    letI := powerSeriesFrobeniusModule d p k
    Module.Flat (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k) := by
  letI := powerSeriesFrobeniusModule d p k
  letI : Module.Free (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k) :=
    (powerSeriesFrobenius_finiteFree d p hp k).1
  infer_instance

include hp in
theorem powerSeriesFrobenius_ringHom_flat :
    letI := powerSeries_expChar d p k
    (frobenius (MvPowerSeries (Fin d) k) p).Flat := by
  letI := powerSeries_expChar d p k
  change @Module.Flat (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k) _ _
    (powerSeriesFrobeniusModule d p k)
  exact powerSeriesFrobenius_module_flat d p hp k
end VasiuICM
#print axioms VasiuICM.powerSeriesFrobenius_module_flat
#print axioms VasiuICM.powerSeriesFrobenius_ringHom_flat
