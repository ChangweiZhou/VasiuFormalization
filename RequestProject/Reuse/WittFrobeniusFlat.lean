import RequestProject.Reuse.WittFrobeniusBasis
import Mathlib.RingTheory.RingHom.Flat

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin d) (WittVector p k)

theorem wittFrobenius_module_flat :
    letI := wittFrobeniusModule d p k
    Module.Flat (S) (S) := by
  letI := wittFrobeniusModule d p k
  letI : Module.Free (S) (S) :=
    (wittFrobenius_finiteFree d p k).1
  exact Module.Flat.of_free

theorem wittFrobenius_ringHom_flat :
    (wittPowerSeriesFrobenius d p k).Flat := by
  change @Module.Flat (S) (S) _ _
    (wittFrobeniusModule d p k)
  exact wittFrobenius_module_flat d p k
end VasiuICM
#print axioms VasiuICM.wittFrobenius_module_flat
#print axioms VasiuICM.wittFrobenius_ringHom_flat
