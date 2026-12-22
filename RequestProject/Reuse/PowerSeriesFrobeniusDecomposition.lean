import RequestProject.Reuse.PowerSeriesResidueReconstruction
import Mathlib.FieldTheory.Perfect

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [CommRing k] [ExpChar k p] [PerfectRing k p]

theorem powerSeries_frobeniusRoot_expand (f : MvPowerSeries (Fin d) k) :
    (MvPowerSeries.map (frobeniusEquiv k p).symm.toRingHom f) ^ p =
      expand p (Nat.ne_of_gt hp) f := by
  rw [← map_frobenius_expand p (Nat.ne_of_gt hp), map_expand]
  congr 1
  ext n
  simpa only [coeff_map] using! frobenius_apply_frobeniusEquiv_symm k p (coeff n f)

def powerSeriesFrobeniusRecombine (v : (Fin d → Fin p) → MvPowerSeries (Fin d) k) :
    MvPowerSeries (Fin d) k := ∑ r, monomial (residueExponent d p r) 1 * (v r) ^ p

theorem powerSeriesFrobeniusRecombine_as_residue
    (v : (Fin d → Fin p) → MvPowerSeries (Fin d) k) :
    powerSeriesFrobeniusRecombine d p k v =
      powerSeriesResidueRecombine d p hp k (fun r => MvPowerSeries.map (frobenius k p) (v r)) := by
  unfold powerSeriesFrobeniusRecombine powerSeriesResidueRecombine
  apply Finset.sum_congr rfl
  intro r _
  rw [← map_expand, map_frobenius_expand]

include hp in
theorem powerSeriesFrobeniusRecombine_injective :
    Function.Injective (powerSeriesFrobeniusRecombine d p k) := by
  intro v w hvw
  have h := powerSeriesResidueRecombine_injective d p hp k
    ((powerSeriesFrobeniusRecombine_as_residue d p hp k v).symm.trans
      (hvw.trans (powerSeriesFrobeniusRecombine_as_residue d p hp k w)))
  funext r
  ext n
  apply (injective_frobenius k p)
  have hn := congrArg (fun z => coeff n (z r)) h
  simpa only [coeff_map] using! hn

include hp in
theorem powerSeriesFrobenius_existsUnique (f : MvPowerSeries (Fin d) k) :
    ∃! v : (Fin d → Fin p) → MvPowerSeries (Fin d) k,
      powerSeriesFrobeniusRecombine d p k v = f := by
  let v := fun r => MvPowerSeries.map (frobeniusEquiv k p).symm.toRingHom
    (powerSeriesResidueComponent d p k r f)
  have hv : powerSeriesFrobeniusRecombine d p k v = f := by
    unfold powerSeriesFrobeniusRecombine
    simp only [v, powerSeries_frobeniusRoot_expand d p hp k]
    exact powerSeriesResidue_reconstruction d p hp k f
  refine ⟨v, hv, ?_⟩
  intro w hw
  exact powerSeriesFrobeniusRecombine_injective d p hp k (hw.trans hv.symm)
end VasiuICM
#print axioms VasiuICM.powerSeries_frobeniusRoot_expand
#print axioms VasiuICM.powerSeriesFrobeniusRecombine_as_residue
#print axioms VasiuICM.powerSeriesFrobeniusRecombine_injective
#print axioms VasiuICM.powerSeriesFrobenius_existsUnique
