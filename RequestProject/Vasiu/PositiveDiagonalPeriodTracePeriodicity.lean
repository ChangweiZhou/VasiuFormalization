import RequestProject.Vasiu.PositiveDiagonalPeriodTraceGerm
import Mathlib.Algebra.Ring.Periodic

/-! Actual finite translation sum, with cyclic reindexing of its first period.
No global trace identity is assumed. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass

private theorem cyclic_sum_range {f : ℕ → ℂ} (d : ℕ) (h : f d = f 0) :
    (∑ k ∈ Finset.range d, f (k+1)) = ∑ k ∈ Finset.range d, f k := by
  have hs : (∑ k ∈ Finset.range d, f (k+1)) + f 0 =
      (∑ k ∈ Finset.range d, f k) + f d :=
    (Finset.sum_range_succ' f d).symm.trans (Finset.sum_range_succ f d)
  rw [h] at hs
  exact add_right_cancel hs

variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)

include hd in
theorem positiveDiagonalPeriodTrace_eq_sum (z : ℂ) :
    positiveDiagonalPeriodTrace J d z =
      (∑ k : Fin d, (periodPair J).weierstrassP (z+(k.val:ℂ)/(d:ℂ))) -
        ∑ k : Fin d, (periodPair J).weierstrassP ((k.val:ℂ)/(d:ℂ)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  simp [positiveDiagonalPeriodTrace, positiveDiagonalPeriodTraceTail,
    Fin.sum_univ_succ, Finset.sum_sub_distrib]
  <;> ring

include hd in
theorem positiveDiagonalPeriodTrace_periodic_small :
    Function.Periodic (positiveDiagonalPeriodTrace J d) (1/(d:ℂ)) := by
  intro z
  rw [positiveDiagonalPeriodTrace_eq_sum J d hd,
    positiveDiagonalPeriodTrace_eq_sum J d hd]
  refine congrArg (· - _) ?_
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (periodPair J).weierstrassP (z+1/(d:ℂ)+(k:ℂ)/(d:ℂ))) d,
    Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (periodPair J).weierstrassP (z+(k:ℂ)/(d:ℂ))) d]
  have he : (fun k : ℕ => (periodPair J).weierstrassP
      (z + 1/(d:ℂ) + (k:ℂ)/(d:ℂ))) =
      (fun k : ℕ => (periodPair J).weierstrassP (z + ((k+1:ℕ):ℂ)/(d:ℂ))) := by
    funext k
    congr 1
    push_cast
    ring
  rw [he]
  apply cyclic_sum_range (f := fun k : ℕ => (periodPair J).weierstrassP (z + (k:ℂ)/(d:ℂ))) d
  have hdC : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  simpa [hdC] using! (periodPair J).weierstrassP_add_coe z
    ⟨1, (periodPair J).ω₁_mem_lattice⟩

include hd in
theorem positiveDiagonalPeriodTrace_periodic_tau :
    Function.Periodic (positiveDiagonalPeriodTrace J d) (period J) := by
  intro z
  rw [positiveDiagonalPeriodTrace_eq_sum J d hd,
    positiveDiagonalPeriodTrace_eq_sum J d hd]
  refine congrArg (· - _) ?_
  apply Finset.sum_congr rfl
  intro k hk
  have h := (periodPair J).weierstrassP_add_coe (z+(k.val:ℂ)/(d:ℂ))
    ⟨period J, (periodPair J).ω₂_mem_lattice⟩
  simpa only [add_assoc, add_left_comm, add_comm] using! h

/-- The trace is periodic under every element of the cyclic kernel preimage. -/
theorem positiveDiagonalPeriodTrace_periodic_of_target
    (w : ℂ) (hw : (d:ℂ)*w ∈ periodLattice (positiveDiagonalPeriodHodge J d hd)) :
    Function.Periodic (positiveDiagonalPeriodTrace J d) w := by
  obtain ⟨m,n,he⟩ := (periodLattice_mem_iff _ _).mp hw
  rw [positiveDiagonalPeriodHodge_period] at he
  have hdC : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hw' : w = (m:ℂ)*(1/(d:ℂ)) + (n:ℂ)*period J := by
    apply (mul_left_cancel₀ hdC)
    rw [← he]
    field_simp [hdC]
  rw [hw']
  exact ((positiveDiagonalPeriodTrace_periodic_small J d hd).int_mul m).add_period
    ((positiveDiagonalPeriodTrace_periodic_tau J d hd).int_mul n)

def positiveDiagonalPeriodDiscrepancy (z : ℂ) : ℂ :=
  positiveDiagonalPeriodTrace J d z - (d:ℂ)^2 *
    (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*z)

theorem positiveDiagonalPeriodDiscrepancy_periodic_of_target
    (w : ℂ) (hw : (d:ℂ)*w ∈ periodLattice (positiveDiagonalPeriodHodge J d hd)) :
    Function.Periodic (positiveDiagonalPeriodDiscrepancy J d hd) w := by
  intro z
  have htrace := positiveDiagonalPeriodTrace_periodic_of_target J d hd w hw z
  have htarget := (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP_add_coe
    ((d:ℂ)*z) ⟨(d:ℂ)*w,hw⟩
  simp only [positiveDiagonalPeriodDiscrepancy, htrace, mul_add, htarget]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodTrace_periodic_small
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodDiscrepancy_periodic_of_target
