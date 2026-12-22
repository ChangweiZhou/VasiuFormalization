import RequestProject.Reuse.WittFinTwoDividedFrobenius
import RequestProject.Reuse.PowerSeriesVariableIdealOrder

/-! UNCOMPILED TA draft: the actual full Witt power-series relation has nonzero
linear term in the maximal cotangent space. No finite quotient is a domain here. -/
noncomputable section
namespace VasiuICM
open IsLocalRing MvPowerSeries
universe uK

theorem wittFinTwoRelation_not_mem_maximalIdeal_sq :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    ((p : S) - MvPowerSeries.X (0 : Fin 2)) ∉ (IsLocalRing.maximalIdeal S)^2 := by
  intro p _ k _ _ _ S
  let K := MvPowerSeries (Fin 2) k
  let ρ : S →+* K := wittPowerSeriesReduction 2 p k
  let J : Ideal K := Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → K))
  let m : Ideal S := IsLocalRing.maximalIdeal S
  have hm : m = (IsLocalRing.maximalIdeal (WittVector p k)).comap
      (MvPowerSeries.constantCoeff : S →+* WittVector p k) :=
    AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.MvPowerSeries_isAdicComplete_maximalIdeal.M4cP4PS.maximalIdeal_eq_comap
  have hmap : Ideal.map ρ m ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    have hf0 : MvPowerSeries.constantCoeff f ∈
        IsLocalRing.maximalIdeal (WittVector p k) := by
      rw [hm] at hf
      exact hf
    have hz : WittVector.constantCoeff (MvPowerSeries.constantCoeff f) = 0 := by
      change MvPowerSeries.constantCoeff f ∈ RingHom.ker WittVector.constantCoeff
      rw [WittVector.ker_constantCoeff]
      rwa [(WittVector.irreducible (k := k) p).maximalIdeal_eq] at hf0
    have hzero : MvPowerSeries.constantCoeff (ρ f) = 0 := by
      change MvPowerSeries.constantCoeff (MvPowerSeries.map WittVector.constantCoeff f) = 0
      rw [MvPowerSeries.constantCoeff_map]
      exact hz
    have horder : (1 : ℕ∞) ≤ (ρ f).order :=
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hzero
    have hmem := powerSeries_mem_variableIdeal_pow_of_order (Fin 2) k 1 (ρ f) horder
    simpa only [pow_one] using! hmem
  intro hE
  have hred : ρ ((p : S) - MvPowerSeries.X (0 : Fin 2)) ∈ J^2 := by
    apply (pow_le_pow_left' hmap 2)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem ρ hE
  have hrel : ρ ((p : S) - MvPowerSeries.X (0 : Fin 2)) =
      -(MvPowerSeries.X (0 : Fin 2) : K) := by
    change MvPowerSeries.map WittVector.constantCoeff
      ((p : S) - MvPowerSeries.X (0 : Fin 2)) = _
    have hp : (p : K) = 0 := by
      rw [← map_natCast (MvPowerSeries.C : k →+* K), CharP.cast_eq_zero k p, map_zero]
    simpa only [map_sub, map_natCast, MvPowerSeries.map_X, hp, zero_sub]
  rw [hrel] at hred
  have hlower : (2 : ℕ∞) ≤ (-(MvPowerSeries.X (0 : Fin 2) : K)).order :=
    powerSeries_order_of_mem_variableIdeal_pow (Fin 2) k 2 _ hred
  have hcoeff : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)
      (-(MvPowerSeries.X (0 : Fin 2) : K)) ≠ 0 := by
    simp only [map_neg, MvPowerSeries.coeff_X, if_pos rfl]
    exact neg_ne_zero.mpr one_ne_zero
  have hupper : (-(MvPowerSeries.X (0 : Fin 2) : K)).order ≤ (1 : ℕ∞) := by
    simpa only [Finsupp.degree_single] using! (MvPowerSeries.order_le hcoeff)
  exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) (hlower.trans hupper)

end VasiuICM
#print axioms VasiuICM.wittFinTwoRelation_not_mem_maximalIdeal_sq
