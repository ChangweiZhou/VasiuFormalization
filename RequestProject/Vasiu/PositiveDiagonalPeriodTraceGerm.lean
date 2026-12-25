import RequestProject.Vasiu.PositiveDiagonalPeriodLattice
import Mathlib.Analysis.Analytic.Constructions

/-! Actual finite first-period translation trace and local pole cancellation.
No global identity or algebraic morphism is assumed. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass
variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)

include hd in
theorem positiveDiagonalPeriod_fraction_not_mem (k : Fin d) (hk : k.val ≠ 0) :
    (k.val : ℂ)/(d:ℂ) ∉ (periodPair J).lattice := by
  intro h
  obtain ⟨m,n,he⟩ := (periodLattice_mem_iff J _).mp h
  have hdC : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have he' : (((d:ℤ)*m : ℤ):ℂ) + (((d:ℤ)*n : ℤ):ℂ)*period J =
      (k.val:ℤ) + (0:ℤ)*period J := by
    have hh := (eq_div_iff hdC).mp he
    push_cast at hh ⊢
    linear_combination hh
  have hm := (period_coefficients_unique J ((d:ℤ)*m) ((d:ℤ)*n) k.val 0 he').1
  have hdivZ : (d:ℤ) ∣ (k.val:ℤ) := ⟨m,hm.symm⟩
  have hdiv : d ∣ k.val := by exact_mod_cast hdivZ
  exact hk (Nat.eq_zero_of_dvd_of_lt hdiv k.isLt)

def positiveDiagonalPeriodTraceTail (z : ℂ) : ℂ :=
  ∑ k : Fin d, if k.val = 0 then 0 else
    (periodPair J).weierstrassP (z+(k.val:ℂ)/(d:ℂ)) -
      (periodPair J).weierstrassP ((k.val:ℂ)/(d:ℂ))

def positiveDiagonalPeriodTrace (z : ℂ) : ℂ :=
  (periodPair J).weierstrassP z + positiveDiagonalPeriodTraceTail J d z

@[simp] theorem positiveDiagonalPeriodTraceTail_zero :
    positiveDiagonalPeriodTraceTail J d 0 = 0 := by simp [positiveDiagonalPeriodTraceTail]

include hd in
theorem positiveDiagonalPeriodTraceTail_analyticAt_zero :
    AnalyticAt ℂ (positiveDiagonalPeriodTraceTail J d) 0 := by
  classical
  unfold positiveDiagonalPeriodTraceTail
  apply Finset.analyticAt_fun_sum
  intro k hk
  split_ifs with hzero
  · exact analyticAt_const
  · have ha := (periodPair J).analyticOnNhd_weierstrassP
      ((k.val:ℂ)/(d:ℂ)) (positiveDiagonalPeriod_fraction_not_mem J d hd k hzero)
    have hb : AnalyticAt ℂ (fun z : ℂ =>
        (periodPair J).weierstrassP (z+(k.val:ℂ)/(d:ℂ))) 0 :=
      AnalyticAt.comp_of_eq ha (f := fun z : ℂ => z+(k.val:ℂ)/(d:ℂ))
        (x := 0) (by fun_prop) (zero_add _)
    exact hb.sub analyticAt_const

theorem positiveDiagonalPeriodTrace_sub_eq_regular (z : ℂ) :
    positiveDiagonalPeriodTrace J d z - (d:ℂ)^2 *
      (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*z) =
    (periodPair J).weierstrassPExcept 0 z + positiveDiagonalPeriodTraceTail J d z -
      (d:ℂ)^2 * (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassPExcept 0 ((d:ℂ)*z) := by
  have hl := (periodPair J).weierstrassPExcept_add (0 : (periodPair J).lattice) z
  have hr := (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassPExcept_add
    (0 : (periodPair (positiveDiagonalPeriodHodge J d hd)).lattice) ((d:ℂ)*z)
  simp only [Submodule.coe_zero,sub_zero] at hl hr
  norm_num at hl hr
  have hp : (d:ℂ)^2 * (1/((d:ℂ)*z)^2) = 1/z^2 := by
    by_cases hz : z=0
    · simp [hz]
    · field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd),hz]
  simp only [one_div] at hp
  unfold positiveDiagonalPeriodTrace
  rw [← hl,← hr,mul_add,hp]
  ring

theorem positiveDiagonalPeriodTrace_discrepancy_analyticAt_zero :
    AnalyticAt ℂ (fun z => positiveDiagonalPeriodTrace J d z - (d:ℂ)^2 *
      (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*z)) 0 := by
  simp_rw [positiveDiagonalPeriodTrace_sub_eq_regular J d hd]
  apply AnalyticAt.sub
  · exact ((periodPair J).analyticAt_weierstrassPExcept 0).add
      (positiveDiagonalPeriodTraceTail_analyticAt_zero J d hd)
  · have ha := (periodPair (positiveDiagonalPeriodHodge J d hd)).analyticAt_weierstrassPExcept 0
    have hb : AnalyticAt ℂ (fun z : ℂ =>
        (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassPExcept 0 ((d:ℂ)*z)) 0 :=
      AnalyticAt.comp_of_eq ha (f := fun z : ℂ => (d:ℂ)*z) (x := 0)
        (by fun_prop) (mul_zero _)
    exact analyticAt_const.mul hb

@[simp] theorem positiveDiagonalPeriodTrace_discrepancy_zero :
    positiveDiagonalPeriodTrace J d 0 - (d:ℂ)^2 *
      (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*0) = 0 := by
  simp [positiveDiagonalPeriodTrace]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriod_fraction_not_mem
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodTrace_discrepancy_analyticAt_zero
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodTrace_discrepancy_zero
