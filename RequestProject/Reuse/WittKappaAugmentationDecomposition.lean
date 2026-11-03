import RequestProject.Reuse.WittKappaAugmentationKernel
import RequestProject.Reuse.WittFullKappaTeichmullerGenerators
import RequestProject.Reuse.PowerSeriesCoordinateDivision

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})

theorem wittKappa_augmentation_decomposition (a : S) :
    ∃ g₀ g₁ : S,
      wittFinTwoFullWittKappa p k a - wittFullCoefficientSection p k (MvPowerSeries.constantCoeff a) =
        WittVector.teichmuller p (p : Q) * wittFinTwoFullWittKappa p k g₀ +
        WittVector.teichmuller p (π (MvPowerSeries.X (1 : Fin 2))) * wittFinTwoFullWittKappa p k g₁ := by
  let f : S := a - MvPowerSeries.C (MvPowerSeries.constantCoeff a)
  have hf : MvPowerSeries.constantCoeff f = 0 := by simp [f]
  obtain ⟨g₀,h₀⟩ := powerSeriesCoordinatePart_dvd (Fin 2) W 0 f
  obtain ⟨g₁,h₁⟩ := powerSeriesCoordinatePart_dvd (Fin 2) W 1 f
  have hd := powerSeriesCoordinatePart_sum (Fin 2) W f hf
  rw [Fin.sum_univ_two, h₀, h₁] at hd
  refine ⟨g₀,g₁,?_⟩
  change wittFinTwoFullWittKappa p k a -
    wittFinTwoFullWittKappa p k (MvPowerSeries.C (MvPowerSeries.constantCoeff a)) = _
  rw [← map_sub]
  change wittFinTwoFullWittKappa p k f = _
  rw [← hd, map_add, map_mul, map_mul, wittFinTwoFullWittKappa_X_zero,
    wittFinTwoFullWittKappa_X]

end VasiuICM
