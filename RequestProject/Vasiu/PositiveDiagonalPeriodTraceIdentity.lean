import RequestProject.Vasiu.PositiveDiagonalPeriodTracePeriodicity
import Mathlib.Analysis.Complex.Liouville

/-! Global finite first-period trace identity, proved by actual periodicity,
local principal-part cancellation and Liouville. No isogeny or scheme map is
assumed or constructed by this analytic statement. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass
variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)

theorem positiveDiagonalPeriod_shift_not_mem
    (z : ℂ) (hz : (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd))
    (k : Fin d) : z+(k.val:ℂ)/(d:ℂ) ∉ (periodPair J).lattice := by
  intro h
  have ht := positiveDiagonalPeriod_lattice J d hd _ h
  have hk : (k.val:ℂ) ∈ periodLattice (positiveDiagonalPeriodHodge J d hd) :=
    (periodLattice_mem_iff _ _).mpr ⟨k.val,0,by simp⟩
  have hs := sub_mem ht hk
  have hdC : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have he : (d:ℂ)*(z+(k.val:ℂ)/(d:ℂ))-(k.val:ℂ) = (d:ℂ)*z := by
    field_simp [hdC]
    <;> ring
  rw [he] at hs
  exact hz hs

theorem positiveDiagonalPeriodDiscrepancy_analyticAt_off_kernel
    (z : ℂ) (hz : (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd)) :
    AnalyticAt ℂ (positiveDiagonalPeriodDiscrepancy J d hd) z := by
  have hs : AnalyticAt ℂ
      (fun w : ℂ => ∑ k : Fin d, (periodPair J).weierstrassP
        (w+(k.val:ℂ)/(d:ℂ))) z := by
    apply Finset.analyticAt_fun_sum
    intro k hk
    exact ((periodPair J).analyticOnNhd_weierstrassP _
      (positiveDiagonalPeriod_shift_not_mem J d hd z hz k)).comp'
        (f := fun w : ℂ => w+(k.val:ℂ)/(d:ℂ)) (x := z) (by fun_prop)
  have ht : AnalyticAt ℂ (fun w : ℂ =>
      (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*w)) z :=
    ((periodPair (positiveDiagonalPeriodHodge J d hd)).analyticOnNhd_weierstrassP _ hz).comp'
      (f := fun w : ℂ => (d:ℂ)*w) (x := z) (by fun_prop)
  have hc := (hs.sub (analyticAt_const (v := ∑ k : Fin d,
    (periodPair J).weierstrassP ((k.val:ℂ)/(d:ℂ))))).sub ((analyticAt_const (v := (d:ℂ)^2)).mul ht)
  change AnalyticAt ℂ (fun w => positiveDiagonalPeriodTrace J d w -
    (d:ℂ)^2 * (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*w)) z
  simp_rw [positiveDiagonalPeriodTrace_eq_sum J d hd]
  exact hc

/-- The cyclic-kernel points are handled by translating the ACTUAL regular
germ at zero; no value at a pole is discarded. -/
theorem positiveDiagonalPeriodDiscrepancy_analyticAt (z : ℂ) :
    AnalyticAt ℂ (positiveDiagonalPeriodDiscrepancy J d hd) z := by
  by_cases hz : (d:ℂ)*z ∈ periodLattice (positiveDiagonalPeriodHodge J d hd)
  · have h0 : AnalyticAt ℂ (positiveDiagonalPeriodDiscrepancy J d hd) 0 :=
      positiveDiagonalPeriodTrace_discrepancy_analyticAt_zero J d hd
    have hp := positiveDiagonalPeriodDiscrepancy_periodic_of_target J d hd z hz
    simpa only [zero_add, hp.sub_eq] using! h0.comp_sub z
  · exact positiveDiagonalPeriodDiscrepancy_analyticAt_off_kernel J d hd z hz

theorem positiveDiagonalPeriodDiscrepancy_eq_zero (z : ℂ) :
    positiveDiagonalPeriodDiscrepancy J d hd z = 0 := by
  have hdiff : Differentiable ℂ (positiveDiagonalPeriodDiscrepancy J d hd) :=
    fun w => (positiveDiagonalPeriodDiscrepancy_analyticAt J d hd w).differentiableAt
  have hcompact := IsZLattice.isCompact_range_of_periodic (periodPair J).lattice
    (positiveDiagonalPeriodDiscrepancy J d hd) hdiff.continuous
    (fun w u hu => positiveDiagonalPeriodDiscrepancy_periodic_of_target J d hd u
      (positiveDiagonalPeriod_lattice J d hd u hu) w)
  exact (hdiff.apply_eq_apply_of_bounded hcompact.isBounded z 0).trans
    (positiveDiagonalPeriodTrace_discrepancy_zero J d hd)

/-- The finite-index lattice identity for the actual represented ℘ functions.
This supplies the analytic coordinate equation, not yet an algebraic isogeny. -/
theorem positiveDiagonalPeriodTrace_identity (z : ℂ) :
    positiveDiagonalPeriodTrace J d z = (d:ℂ)^2 *
      (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*z) :=
  sub_eq_zero.mp (positiveDiagonalPeriodDiscrepancy_eq_zero J d hd z)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodDiscrepancy_analyticAt
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodTrace_identity
