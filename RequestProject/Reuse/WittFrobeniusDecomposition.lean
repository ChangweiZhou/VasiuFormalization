import RequestProject.Reuse.PowerSeriesResidueReconstruction
import RequestProject.Reuse.WittPowerSeriesFrobeniusReduction

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin d) (WittVector p k)
local notation "σ" => wittPowerSeriesFrobenius d p k

theorem wittPowerSeriesFrobenius_as_expand (f : S) :
    σ f = expand p (Fact.out : p.Prime).ne_zero (MvPowerSeries.map WittVector.frobenius f) :=
  map_expand p (Fact.out : p.Prime).ne_zero WittVector.frobenius f

theorem wittPowerSeriesFrobenius_inverse_coeff (f : S) :
    σ (MvPowerSeries.map (WittVector.frobeniusEquiv p k).symm.toRingHom f) =
      expand p (Fact.out : p.Prime).ne_zero f := by
  rw [wittPowerSeriesFrobenius_as_expand]
  congr 1
  apply MvPowerSeries.ext
  intro n
  simpa only [coeff_map, RingEquiv.coe_toRingHom] using!
    (WittVector.frobeniusEquiv p k).apply_symm_apply (coeff n f)

def wittFrobeniusRecombine (v : (Fin d → Fin p) → S) : S :=
  ∑ r, monomial (residueExponent d p r) 1 * σ (v r)

theorem wittFrobeniusRecombine_as_residue (v : (Fin d → Fin p) → S) :
    wittFrobeniusRecombine d p k v =
      powerSeriesResidueRecombine d p (Fact.out : p.Prime).pos (WittVector p k)
        (fun r => MvPowerSeries.map WittVector.frobenius (v r)) := by
  unfold wittFrobeniusRecombine powerSeriesResidueRecombine
  apply Finset.sum_congr rfl
  intro r _
  rw [wittPowerSeriesFrobenius_as_expand]

theorem wittFrobeniusRecombine_injective : Function.Injective (wittFrobeniusRecombine d p k) := by
  intro v w h
  have hc := powerSeriesResidueRecombine_injective d p (Fact.out : p.Prime).pos (WittVector p k)
    ((wittFrobeniusRecombine_as_residue d p k v).symm.trans
      (h.trans (wittFrobeniusRecombine_as_residue d p k w)))
  funext r
  apply MvPowerSeries.ext
  intro n
  apply (WittVector.frobenius_bijective p k).injective
  have hn := congrArg (fun z => coeff n (z r)) hc
  simpa only [coeff_map] using! hn

theorem wittFrobenius_existsUnique (f : S) :
    ∃! v : (Fin d → Fin p) → S, wittFrobeniusRecombine d p k v = f := by
  let v := fun r => MvPowerSeries.map (WittVector.frobeniusEquiv p k).symm.toRingHom
    (powerSeriesResidueComponent d p (WittVector p k) r f)
  have hv : wittFrobeniusRecombine d p k v = f := by
    unfold wittFrobeniusRecombine
    simp only [v, wittPowerSeriesFrobenius_inverse_coeff]
    exact powerSeriesResidue_reconstruction d p (Fact.out : p.Prime).pos (WittVector p k) f
  refine ⟨v, hv, ?_⟩
  intro w hw
  exact wittFrobeniusRecombine_injective d p k (hw.trans hv.symm)

end VasiuICM
