import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import RequestProject.Vasiu.StandardModularEllipticLattice

/-!
# The represented Weierstrass equation from a modular period pair

This module isolates the first algebraic object in the classical comparison
between the represented period lattice and complex elliptic moduli.  The
actual `PeriodPair` attached to a represented Hodge point supplies the
Weierstrass invariants `g₂` and `g₃`; the resulting short Weierstrass equation
is recorded exactly, and the represented `℘`-parametrization satisfies it.

The nonvanishing of the displayed discriminant is deliberately not asserted
here.  It is the remaining analytic theorem needed before this equation can
be promoted to an element of `StandardModularJLine.ComplexEllipticModel`.
-/

namespace VasiuICM
namespace StandardModularPeriodWeierstrass

open ModularCurveShimura
open StandardModularEllipticLattice
open PeriodPair
open Filter Set
open scoped Topology

/-- The short Weierstrass equation determined by the actual represented
period-pair invariants. -/
noncomputable def model (J : HodgeDomain) : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, -(periodPair J).g₂ / 4, -(periodPair J).g₃ / 4⟩

/-- The discriminant of the represented period equation is exactly the
classical lattice expression `g₂^3 - 27 g₃^2`. -/
theorem model_delta (J : HodgeDomain) :
    (model J).Δ = (periodPair J).g₂ ^ 3 - 27 * (periodPair J).g₃ ^ 2 := by
  simp only [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-! The exact algebraic entry condition for the represented equation is now
isolated.  The nonvanishing on the right is the remaining analytic theorem;
this equivalence does not supply it as an assumption. -/
theorem model_isElliptic_iff_delta_ne_zero (J : HodgeDomain) :
    (model J).IsElliptic ↔
      (periodPair J).g₂ ^ 3 - 27 * (periodPair J).g₃ ^ 2 ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, model_delta]
  exact isUnit_iff_ne_zero

/-! The algebraic shape of the remaining discriminant obstruction is now
isolated.  A vanishing discriminant can have at most one simple root; this is
the exact fact needed to combine the three represented half-period roots. -/
theorem simple_cubic_roots_eq_of_discriminant_eq_zero
    {r s g₂ g₃ : ℂ}
    (hr : 4 * r ^ 3 - g₂ * r - g₃ = 0)
    (hs : 4 * s ^ 3 - g₂ * s - g₃ = 0)
    (hr' : 12 * r ^ 2 - g₂ ≠ 0)
    (hs' : 12 * s ^ 2 - g₂ ≠ 0)
    (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 = 0) :
    r = s := by
  by_contra hrs
  have hg₃ : g₃ = 4 * r ^ 3 - g₂ * r := by
    linear_combination -hr
  have hfactor (x : ℂ) :
      4 * x ^ 3 - g₂ * x - g₃ =
        (x - r) * (4 * x ^ 2 + 4 * r * x + 4 * r ^ 2 - g₂) := by
    rw [hg₃]
    ring
  have hq : 4 * s ^ 2 + 4 * r * s + 4 * r ^ 2 - g₂ = 0 := by
    rw [hfactor] at hs
    rcases mul_eq_zero.mp hs with hsr | hq
    · exact False.elim (hrs (sub_eq_zero.mp hsr).symm)
    · exact hq
  have hdisc_factor :
      g₂ ^ 3 - 27 * g₃ ^ 2 =
        (g₂ - 12 * r ^ 2) ^ 2 * (g₂ - 3 * r ^ 2) := by
    rw [hg₃]
    ring
  have hprod :
      (g₂ - 12 * r ^ 2) ^ 2 * (g₂ - 3 * r ^ 2) = 0 := by
    rw [← hdisc_factor, hΔ]
  have hfirst : g₂ - 12 * r ^ 2 ≠ 0 := by
    intro h
    apply hr'
    linear_combination -h
  have hsecond : g₂ - 3 * r ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hfirst)
  have hg₂ : g₂ = 3 * r ^ 2 := by
    exact sub_eq_zero.mp hsecond
  have hsq : (2 * s + r) ^ 2 = 0 := by
    rw [hg₂] at hq
    linear_combination hq
  have hlin : 2 * s + r = 0 := by
    rcases mul_eq_zero.mp (show (2 * s + r) * (2 * s + r) = 0 by
      simpa [pow_two] using! hsq) with h | h
    · exact h
    · exact h
  have hsval : s = -r / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    linear_combination hlin
  apply hs'
  rw [hg₂, hsval]
  ring

/-- The represented `℘`-function is not locally constant at any point off its
lattice: `℘ - r` has finite analytic order there. -/
theorem analyticOrder_sub_finite {L : PeriodPair} {z₀ r : ℂ}
    (hz₀ : z₀ ∉ L.lattice) :
    analyticOrderAt (fun z ↦ ℘[L] z - r) z₀ ≠ ⊤ := by
  intro htop
  have hzero : ∀ᶠ z in 𝓝 z₀, ℘[L] z - r = 0 :=
    analyticOrderAt_eq_top.mp htop
  have hU : IsConnected (L.lattice : Set ℂ)ᶜ :=
    Set.Countable.isConnected_compl_of_one_lt_rank (E := ℂ) (by simp)
      (countable_of_Lindelof_of_discrete (X := L.lattice))
  have hanalytic : AnalyticOnNhd ℂ (fun z ↦ ℘[L] z - r) (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_weierstrassP.sub analyticOnNhd_const
  have hzeroOn : Set.EqOn (fun z ↦ ℘[L] z - r) 0 (L.lattice : Set ℂ)ᶜ :=
    hanalytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hU.isPreconnected hz₀ hzero
  have htop₀ : meromorphicOrderAt (fun z ↦ ℘[L] z - r) 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (L.compl_lattice_diff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hzne
    apply hzeroOn
    intro hzL
    exact hz ⟨hzL, by simpa using! hzne⟩
  have horder : meromorphicOrderAt (fun z ↦ ℘[L] z - r) 0 = -2 := by
    by_cases hr : r = 0
    · subst r
      simpa using! L.order_weierstrassP 0 (zero_mem L.lattice)
    · have hc : meromorphicOrderAt (fun _ : ℂ ↦ -r) 0 = 0 := by
        rw [meromorphicOrderAt_const]
        simp [hr]
      have hlt : meromorphicOrderAt ℘[L] 0 <
          meromorphicOrderAt (fun _ : ℂ ↦ -r) 0 := by
        rw [L.order_weierstrassP 0 (zero_mem L.lattice), hc]
        apply WithTop.coe_lt_coe.mpr
        norm_num
      have hadd := meromorphicOrderAt_add_eq_left_of_lt
          (f₁ := ℘[L]) (f₂ := fun _ : ℂ ↦ -r) (by fun_prop) hlt
      rw [L.order_weierstrassP 0 (zero_mem L.lattice)] at hadd
      have hfun : (fun z ↦ ℘[L] z - r) =
          ℘[L] + (fun _ : ℂ ↦ -r) := by
        funext z
        simp [sub_eq_add_neg]
      rw [hfun]
      exact hadd
  rw [horder] at htop₀
  simpa using! htop₀

/-- A value of the represented `℘`-function away from its lattice cannot be a
repeated root of its cubic equation.  This is the local analytic
order-of-vanishing obstruction needed for the discriminant argument. -/
theorem weierstrassP_value_not_repeated_root {L : PeriodPair} {z₀ r : ℂ}
    (hz₀ : z₀ ∉ L.lattice)
    (hvalue : ℘[L] z₀ = r)
    (hroot : 4 * r ^ 3 - L.g₂ * r - L.g₃ = 0)
    (hderivroot : 12 * r ^ 2 - L.g₂ = 0) : False := by
  let f : ℂ → ℂ := ℘[L]
  have hf : AnalyticAt ℂ f z₀ := L.analyticOnNhd_weierstrassP z₀ hz₀
  have hF : AnalyticAt ℂ (fun z ↦ f z - r) z₀ := hf.sub analyticAt_const
  have hm_top : analyticOrderAt (fun z ↦ f z - r) z₀ ≠ ⊤ := by
    simpa [f] using! (analyticOrder_sub_finite (L := L) hz₀)
  have hderiv_order : analyticOrderAt (deriv f) z₀ + 1 =
      analyticOrderAt (fun z ↦ f z - r) z₀ := by
    rw [← hvalue]
    simpa [sub_eq_add_neg] using! hf.analyticOrderAt_deriv_add_one
  have hderiv_top : analyticOrderAt (deriv f) z₀ ≠ ⊤ := by
    intro hd
    rw [hd] at hderiv_order
    exact hm_top (by simpa using! hderiv_order.symm)
  have hg₂ : L.g₂ = 12 * r ^ 2 := by
    linear_combination -hderivroot
  have hg₃ : L.g₃ = -8 * r ^ 3 := by
    rw [hg₂] at hroot
    linear_combination -hroot
  have hfactor : (fun z ↦ 4 * f z ^ 3 - L.g₂ * f z - L.g₃) =
      (fun z ↦ 4 * (f z - r) ^ 2 * (f z + 2 * r)) := by
    funext z
    rw [hg₂, hg₃]
    ring
  have heq : (fun z ↦ (deriv f z) ^ 2) =ᶠ[𝓝 z₀]
      (fun z ↦ 4 * (f z - r) ^ 2 * (f z + 2 * r)) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz₀] with z hz
    calc
      (deriv f z) ^ 2 = PeriodPair.derivWeierstrassP L z ^ 2 := by
        change (deriv ℘[L] z) ^ 2 = PeriodPair.derivWeierstrassP L z ^ 2
        rw [L.deriv_weierstrassP]
      _ = 4 * f z ^ 3 - L.g₂ * f z - L.g₃ := by
        simpa [f] using! L.derivWeierstrassP_sq z hz
      _ = 4 * (f z - r) ^ 2 * (f z + 2 * r) := congrFun hfactor z
  have hleft : analyticOrderAt (fun z ↦ (deriv f z) ^ 2) z₀ =
      2 • analyticOrderAt (deriv f) z₀ := by
    simpa [Pi.pow_apply] using! analyticOrderAt_pow hf.deriv 2
  have hr_cases : r = 0 ∨ r ≠ 0 := eq_or_ne r 0
  rcases hr_cases with rfl | hr
  · have hright0 : analyticOrderAt (fun z ↦ 4 * f z ^ 3) z₀ =
        3 • analyticOrderAt f z₀ := by
      have hconst : AnalyticAt ℂ (fun _ : ℂ ↦ (4 : ℂ)) z₀ := analyticAt_const
      have hconst_order : analyticOrderAt (fun _ : ℂ ↦ (4 : ℂ)) z₀ = 0 :=
        hconst.analyticOrderAt_eq_zero.mpr (by norm_num)
      have hmul := analyticOrderAt_mul hconst (hf.pow 3)
      calc
        analyticOrderAt (fun z ↦ 4 * f z ^ 3) z₀ =
            analyticOrderAt ((fun _ : ℂ ↦ (4 : ℂ)) * (f ^ 3)) z₀ := by
              congr 1
        _ = analyticOrderAt (fun _ : ℂ ↦ (4 : ℂ)) z₀ +
              analyticOrderAt (f ^ 3) z₀ := hmul
        _ = 3 • analyticOrderAt f z₀ := by
              simp [analyticOrderAt_pow hf 3, hconst_order]
    have hright : analyticOrderAt
        (fun z ↦ 4 * (f z - 0) ^ 2 * (f z + 2 * (0 : ℂ))) z₀ =
        3 • analyticOrderAt f z₀ := by
      have hfun0 : (fun z ↦ 4 * (f z - 0) ^ 2 * (f z + 2 * (0 : ℂ))) =
          (fun z ↦ 4 * f z ^ 3) := by
        funext z
        ring
      rw [hfun0]
      exact hright0
    have heq_order := analyticOrderAt_congr heq
    rw [hleft, hright] at heq_order
    have hderiv_order0 : analyticOrderAt (deriv f) z₀ + 1 = analyticOrderAt f z₀ := by
      simpa only [sub_zero] using! hderiv_order
    have hm_top0 : analyticOrderAt f z₀ ≠ ⊤ := by
      simpa only [sub_zero] using! hm_top
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hm_top0
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hderiv_top
    rw [← hm, ← hd] at hderiv_order0 heq_order
    have hderiv_nat : d + 1 = m := by exact_mod_cast hderiv_order0
    have heq_order' : ((2 • d : ℕ) : ℕ∞) = ((3 • m : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_smul_eq_nsmul] using! heq_order
    have heq_nat : (2 • d : ℕ) = (3 • m : ℕ) := by
      exact_mod_cast heq_order'
    change 2 * d = 3 * m at heq_nat
    omega
  · have hplus : AnalyticAt ℂ (fun z ↦ f z + 2 * r) z₀ :=
      hf.add analyticAt_const
    have hplus_zero : analyticOrderAt (fun z ↦ f z + 2 * r) z₀ = 0 := by
      apply hplus.analyticOrderAt_eq_zero.mpr
      have hvalue_f : f z₀ = r := by simpa [f] using! hvalue
      rw [hvalue_f]
      intro h
      apply hr
      have hthree : (3 : ℂ) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp hthree).resolve_left (by norm_num)
    have hright : analyticOrderAt
        (fun z ↦ 4 * (f z - r) ^ 2 * (f z + 2 * r)) z₀ =
        2 • analyticOrderAt (fun z ↦ f z - r) z₀ := by
      have hconst : AnalyticAt ℂ (fun _ : ℂ ↦ (4 : ℂ)) z₀ := analyticAt_const
      have hconst_order : analyticOrderAt (fun _ : ℂ ↦ (4 : ℂ)) z₀ = 0 :=
        hconst.analyticOrderAt_eq_zero.mpr (by norm_num)
      have hinner : analyticOrderAt (fun z ↦ (f z - r) ^ 2) z₀ =
          2 • analyticOrderAt (fun z ↦ f z - r) z₀ := by
        simpa only [Pi.pow_apply] using! analyticOrderAt_pow hF 2
      have hinnerMul : analyticOrderAt (fun z ↦ 4 * (f z - r) ^ 2) z₀ =
          analyticOrderAt (fun _ : ℂ ↦ (4 : ℂ)) z₀ +
            analyticOrderAt (fun z ↦ (f z - r) ^ 2) z₀ := by
        simpa only [Pi.mul_apply, Pi.pow_apply] using!
          analyticOrderAt_mul hconst (hF.pow 2)
      have houter : analyticOrderAt
          (fun z ↦ 4 * (f z - r) ^ 2 * (f z + 2 * r)) z₀ =
          analyticOrderAt (fun z ↦ 4 * (f z - r) ^ 2) z₀ +
            analyticOrderAt (fun z ↦ f z + 2 * r) z₀ := by
        simpa only [Pi.mul_apply, Pi.pow_apply] using!
          analyticOrderAt_mul (hconst.mul (hF.pow 2)) hplus
      calc
        analyticOrderAt (fun z ↦ 4 * (f z - r) ^ 2 * (f z + 2 * r)) z₀ =
            analyticOrderAt (fun z ↦ 4 * (f z - r) ^ 2) z₀ +
              analyticOrderAt (fun z ↦ f z + 2 * r) z₀ := houter
        _ = (analyticOrderAt (fun _ : ℂ ↦ (4 : ℂ)) z₀ +
              analyticOrderAt (fun z ↦ (f z - r) ^ 2) z₀) +
              analyticOrderAt (fun z ↦ f z + 2 * r) z₀ := by rw [hinnerMul]
        _ = 2 • analyticOrderAt (fun z ↦ f z - r) z₀ := by
            simp [hinner, hplus_zero, hconst_order]
    have heq_order := analyticOrderAt_congr heq
    rw [hleft, hright] at heq_order
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hm_top
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hderiv_top
    rw [← hm, ← hd] at hderiv_order heq_order
    have hderiv_nat : d + 1 = m := by exact_mod_cast hderiv_order
    have heq_order' : ((2 • d : ℕ) : ℕ∞) = ((2 • m : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_smul_eq_nsmul] using! heq_order
    have heq_nat : (2 • d : ℕ) = (2 • m : ℕ) := by
      exact_mod_cast heq_order'
    change 2 * d = 2 * m at heq_nat
    omega

/-! A point whose double is a lattice point is a root of the represented
cubic.  This root equation is kept separate from the simplicity theorem so
the algebraic discriminant argument can use both facts at the exact point. -/
theorem weierstrassP_halfPeriod_cubic_root_of {L : PeriodPair} {h : ℂ}
    (hh : h + h ∈ L.lattice) (hnot : h ∉ L.lattice) :
    4 * (PeriodPair.weierstrassP L h) ^ 3 -
      L.g₂ * PeriodPair.weierstrassP L h - L.g₃ = 0 := by
  have hderiv : PeriodPair.derivWeierstrassP L h = 0 := by
    have hperiod := L.derivWeierstrassP_add_coe (-h) ⟨h + h, hh⟩
    have hodd := L.derivWeierstrassP_neg h
    have heq : -h + (h + h) = h := by ring
    have hsymm : PeriodPair.derivWeierstrassP L h =
        -PeriodPair.derivWeierstrassP L h := by
      calc
        PeriodPair.derivWeierstrassP L h =
            PeriodPair.derivWeierstrassP L (-h + (h + h)) := by rw [heq]
        _ = PeriodPair.derivWeierstrassP L (-h) := hperiod
        _ = -PeriodPair.derivWeierstrassP L h := hodd
    have hsum : PeriodPair.derivWeierstrassP L h +
        PeriodPair.derivWeierstrassP L h = 0 := by
      calc
        _ = PeriodPair.derivWeierstrassP L h +
            (-PeriodPair.derivWeierstrassP L h) :=
          congrArg (fun z ↦ PeriodPair.derivWeierstrassP L h + z) hsymm
        _ = 0 := add_neg_cancel _
    have htwo : (2 : ℂ) * PeriodPair.derivWeierstrassP L h = 0 := by
      calc
        (2 : ℂ) * PeriodPair.derivWeierstrassP L h =
            PeriodPair.derivWeierstrassP L h + PeriodPair.derivWeierstrassP L h := by ring
        _ = 0 := hsum
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hsq := L.derivWeierstrassP_sq h hnot
  rw [hderiv] at hsq
  simpa using! hsq.symm

theorem weierstrassP_first_halfPeriod_cubic_root (L : PeriodPair) :
    4 * (PeriodPair.weierstrassP L (L.ω₁ / 2)) ^ 3 -
      L.g₂ * PeriodPair.weierstrassP L (L.ω₁ / 2) - L.g₃ = 0 := by
  apply weierstrassP_halfPeriod_cubic_root_of
  · simpa [show (L.ω₁ / 2) + (L.ω₁ / 2) = L.ω₁ by ring] using! L.ω₁_mem_lattice
  · simpa [inv_mul_eq_div] using! L.ω₁_div_two_notMem_lattice

theorem weierstrassP_second_halfPeriod_cubic_root (L : PeriodPair) :
    4 * (PeriodPair.weierstrassP L (L.ω₂ / 2)) ^ 3 -
      L.g₂ * PeriodPair.weierstrassP L (L.ω₂ / 2) - L.g₃ = 0 := by
  apply weierstrassP_halfPeriod_cubic_root_of
  · simpa [show (L.ω₂ / 2) + (L.ω₂ / 2) = L.ω₂ by ring] using! L.ω₂_mem_lattice
  · simpa [inv_mul_eq_div] using! L.ω₂_div_two_notMem_lattice

theorem weierstrassP_third_halfPeriod_cubic_root (L : PeriodPair) :
    4 * (PeriodPair.weierstrassP L ((L.ω₁ + L.ω₂) / 2)) ^ 3 -
      L.g₂ * PeriodPair.weierstrassP L ((L.ω₁ + L.ω₂) / 2) - L.g₃ = 0 := by
  apply weierstrassP_halfPeriod_cubic_root_of
  · have hmem : L.ω₁ + L.ω₂ ∈ L.lattice :=
      add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    simpa [show ((L.ω₁ + L.ω₂) / 2) + ((L.ω₁ + L.ω₂) / 2) =
      L.ω₁ + L.ω₂ by ring] using hmem
  · intro hmem
    have hmem' : (1 / 2 : ℚ) * L.ω₁ + (1 / 2 : ℚ) * L.ω₂ ∈ L.lattice := by
      convert hmem using 1 <;> norm_num [div_eq_mul_inv] <;> ring
    have hden :=
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).mp hmem'
    norm_num at hden

/-- The `℘`-value at the first represented half-period is a simple root of
the associated cubic. -/
theorem weierstrassP_halfPeriod_cubic_root_simple (L : PeriodPair) :
    12 * (PeriodPair.weierstrassP L (L.ω₁ / 2)) ^ 2 - L.g₂ ≠ 0 := by
  intro hderivroot
  let h : ℂ := L.ω₁ / 2
  have hh : h + h ∈ L.lattice := by
    simpa [h] using! L.ω₁_mem_lattice
  have hderiv : PeriodPair.derivWeierstrassP L h = 0 := by
    have hperiod := L.derivWeierstrassP_add_coe (-h) ⟨h + h, hh⟩
    have hodd := L.derivWeierstrassP_neg h
    have heq : -h + (h + h) = h := by ring
    have hsymm : PeriodPair.derivWeierstrassP L h =
        -PeriodPair.derivWeierstrassP L h := by
      calc
        PeriodPair.derivWeierstrassP L h =
            PeriodPair.derivWeierstrassP L (-h + (h + h)) := by rw [heq]
        _ = PeriodPair.derivWeierstrassP L (-h) := hperiod
        _ = -PeriodPair.derivWeierstrassP L h := hodd
    have hsum : PeriodPair.derivWeierstrassP L h +
        PeriodPair.derivWeierstrassP L h = 0 := by
      calc
        _ = PeriodPair.derivWeierstrassP L h +
            (-PeriodPair.derivWeierstrassP L h) :=
          congrArg (fun z ↦ PeriodPair.derivWeierstrassP L h + z) hsymm
        _ = 0 := add_neg_cancel _
    have htwo : (2 : ℂ) * PeriodPair.derivWeierstrassP L h = 0 := by
      calc
        (2 : ℂ) * PeriodPair.derivWeierstrassP L h =
            PeriodPair.derivWeierstrassP L h + PeriodPair.derivWeierstrassP L h := by ring
        _ = 0 := hsum
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hnot : h ∉ L.lattice := by
    simpa [h] using! L.ω₁_div_two_notMem_lattice
  have hroot : 4 * (PeriodPair.weierstrassP L h) ^ 3 -
      L.g₂ * PeriodPair.weierstrassP L h - L.g₃ = 0 := by
    have hsq := L.derivWeierstrassP_sq h hnot
    rw [hderiv] at hsq
    simpa using! hsq.symm
  apply weierstrassP_value_not_repeated_root (L := L) (z₀ := h)
    (r := PeriodPair.weierstrassP L h) hnot rfl hroot
  simpa [h] using! hderivroot

/-! The preceding statement used the first period only to name one concrete
half-period. The actual local analytic argument works at every point whose
double is a lattice point. -/

theorem weierstrassP_halfPeriod_cubic_root_simple_of {L : PeriodPair} {h : ℂ}
    (hh : h + h ∈ L.lattice) (hnot : h ∉ L.lattice) :
    12 * (PeriodPair.weierstrassP L h) ^ 2 - L.g₂ ≠ 0 := by
  intro hderivroot
  have hderiv : PeriodPair.derivWeierstrassP L h = 0 := by
    have hperiod := L.derivWeierstrassP_add_coe (-h) ⟨h + h, hh⟩
    have hodd := L.derivWeierstrassP_neg h
    have heq : -h + (h + h) = h := by ring
    have hsymm : PeriodPair.derivWeierstrassP L h =
        -PeriodPair.derivWeierstrassP L h := by
      calc
        PeriodPair.derivWeierstrassP L h =
            PeriodPair.derivWeierstrassP L (-h + (h + h)) := by rw [heq]
        _ = PeriodPair.derivWeierstrassP L (-h) := hperiod
        _ = -PeriodPair.derivWeierstrassP L h := hodd
    have hsum : PeriodPair.derivWeierstrassP L h +
        PeriodPair.derivWeierstrassP L h = 0 := by
      calc
        _ = PeriodPair.derivWeierstrassP L h +
            (-PeriodPair.derivWeierstrassP L h) :=
          congrArg (fun z => PeriodPair.derivWeierstrassP L h + z) hsymm
        _ = 0 := add_neg_cancel _
    have htwo : (2 : ℂ) * PeriodPair.derivWeierstrassP L h = 0 := by
      calc
        (2 : ℂ) * PeriodPair.derivWeierstrassP L h =
            PeriodPair.derivWeierstrassP L h + PeriodPair.derivWeierstrassP L h := by ring
        _ = 0 := hsum
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hroot : 4 * (PeriodPair.weierstrassP L h) ^ 3 -
      L.g₂ * PeriodPair.weierstrassP L h - L.g₃ = 0 := by
    have hsq := L.derivWeierstrassP_sq h hnot
    rw [hderiv] at hsq
    simpa using! hsq.symm
  exact weierstrassP_value_not_repeated_root hnot rfl hroot hderivroot

theorem weierstrassP_second_halfPeriod_cubic_root_simple (L : PeriodPair) :
    12 * (PeriodPair.weierstrassP L (L.ω₂ / 2)) ^ 2 - L.g₂ ≠ 0 := by
  apply weierstrassP_halfPeriod_cubic_root_simple_of
  · simpa [show (L.ω₂ / 2) + (L.ω₂ / 2) = L.ω₂ by ring] using! L.ω₂_mem_lattice
  · simpa [inv_mul_eq_div] using! L.ω₂_div_two_notMem_lattice

theorem weierstrassP_third_halfPeriod_cubic_root_simple (L : PeriodPair) :
    12 * (PeriodPair.weierstrassP L ((L.ω₁ + L.ω₂) / 2)) ^ 2 - L.g₂ ≠ 0 := by
  apply weierstrassP_halfPeriod_cubic_root_simple_of
  · have hmem : L.ω₁ + L.ω₂ ∈ L.lattice :=
      add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    simpa [show ((L.ω₁ + L.ω₂) / 2) + ((L.ω₁ + L.ω₂) / 2) =
      L.ω₁ + L.ω₂ by ring] using hmem
  · intro hmem
    have hmem' : (1 / 2 : ℚ) * L.ω₁ + (1 / 2 : ℚ) * L.ω₂ ∈ L.lattice := by
      convert hmem using 1 <;> norm_num [div_eq_mul_inv] <;> ring
    have hden :=
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).mp hmem'
    norm_num at hden

/-! All three nonzero two-torsion candidates supplied by the period pair are
locally simple for the actual cubic. Their pairwise separation is the
remaining global lattice theorem needed for the discriminant. -/
theorem weierstrassP_halfPeriod_cubic_roots_simple (L : PeriodPair) :
    (12 * (PeriodPair.weierstrassP L (L.ω₁ / 2)) ^ 2 - L.g₂ ≠ 0) ∧
      (12 * (PeriodPair.weierstrassP L (L.ω₂ / 2)) ^ 2 - L.g₂ ≠ 0) ∧
      (12 * (PeriodPair.weierstrassP L ((L.ω₁ + L.ω₂) / 2)) ^ 2 - L.g₂ ≠ 0) := by
  exact ⟨weierstrassP_halfPeriod_cubic_root_simple L,
    weierstrassP_second_halfPeriod_cubic_root_simple L,
    weierstrassP_third_halfPeriod_cubic_root_simple L⟩

/-! The three exact half-period roots are forced to collide if the lattice
discriminant vanishes.  Their already-proved simple-root facts are essential:
this is a precise reduction to pairwise branch-value separation, not a
nonvanishing assumption. -/
theorem weierstrassP_halfPeriod_values_eq_of_delta_eq_zero (L : PeriodPair)
    (hΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 0) :
    PeriodPair.weierstrassP L (L.ω₁ / 2) =
        PeriodPair.weierstrassP L (L.ω₂ / 2) ∧
      PeriodPair.weierstrassP L (L.ω₁ / 2) =
        PeriodPair.weierstrassP L ((L.ω₁ + L.ω₂) / 2) := by
  constructor
  · apply simple_cubic_roots_eq_of_discriminant_eq_zero
      (weierstrassP_first_halfPeriod_cubic_root L)
      (weierstrassP_second_halfPeriod_cubic_root L)
      (weierstrassP_halfPeriod_cubic_root_simple L)
      (weierstrassP_second_halfPeriod_cubic_root_simple L) hΔ
  · apply simple_cubic_roots_eq_of_discriminant_eq_zero
      (weierstrassP_first_halfPeriod_cubic_root L)
      (weierstrassP_third_halfPeriod_cubic_root L)
      (weierstrassP_halfPeriod_cubic_root_simple L)
      (weierstrassP_third_halfPeriod_cubic_root_simple L) hΔ

/-! The exact contrapositive interface for the remaining analytic theorem is
now exposed at the arbitrary represented period-pair level.  It is an honest
consequence of the collision theorem above; it does not assert the missing
branch-value separation. -/
theorem weierstrassP_delta_ne_zero_of_halfPeriod_value_ne (L : PeriodPair)
    (hsep : PeriodPair.weierstrassP L (L.ω₁ / 2) ≠
      PeriodPair.weierstrassP L (L.ω₂ / 2)) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  intro hΔ
  exact hsep
    (weierstrassP_halfPeriod_values_eq_of_delta_eq_zero L hΔ).1

private theorem half_period_difference_not_mem_lattice
    (L : PeriodPair) :
    L.ω₁ / 2 - L.ω₂ / 2 ∉ L.lattice := by
  intro h
  have h' : (1 / 2 : ℚ) * L.ω₁ + (-1 / 2 : ℚ) * L.ω₂ ∈ L.lattice := by
    convert h using 1 <;> norm_num [div_eq_mul_inv] <;> ring
  have hd := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).mp h'
  norm_num at hd

/-- The three nonzero two-torsion classes represented by the pair of periods
are pairwise distinct in `ℂ / L.lattice`.  This is the exact algebraic
prerequisite for turning the missing global `℘` fibre theorem into branch-value
separation; it does not itself assert separation of their `℘`-values. -/
theorem half_period_points_pairwise_distinct_mod_lattice
    (L : PeriodPair) :
    (¬ ∃ l : L.lattice, L.ω₁ / 2 = L.ω₂ / 2 + l) ∧
    (¬ ∃ l : L.lattice,
      L.ω₁ / 2 = (L.ω₁ + L.ω₂) / 2 + l) ∧
    (¬ ∃ l : L.lattice,
      L.ω₂ / 2 = (L.ω₁ + L.ω₂) / 2 + l) := by
  have h12 : ¬ ∃ l : L.lattice, L.ω₁ / 2 = L.ω₂ / 2 + l := by
    rintro ⟨l, h⟩
    apply half_period_difference_not_mem_lattice L
    have heq : L.ω₁ / 2 - L.ω₂ / 2 = (l : ℂ) := by
      rw [h]
      ring
    rw [heq]
    exact l.property
  refine ⟨h12, ?_, ?_⟩
  · rintro ⟨l, h⟩
    apply L.ω₂_div_two_notMem_lattice
    have heq : L.ω₂ / 2 = -(l : ℂ) := by
      linear_combination -h
    rw [heq]
    exact neg_mem l.property
  · rintro ⟨l, h⟩
    apply L.ω₁_div_two_notMem_lattice
    have heq : L.ω₁ / 2 = -(l : ℂ) := by
      linear_combination -h
    rw [heq]
    exact neg_mem l.property

/-- The actual point of the represented short Weierstrass equation supplied
by the Weierstrass `℘`-function away from the period lattice. -/
noncomputable def point (J : HodgeDomain) (z : ℂ) : ℂ × ℂ :=
  (PeriodPair.weierstrassP (periodPair J) z,
    PeriodPair.derivWeierstrassP (periodPair J) z / 2)

/-- The represented `℘`-point satisfies the exact short Weierstrass equation. -/
theorem point_on_model (J : HodgeDomain) (z : ℂ)
    (hz : z ∉ (periodPair J).lattice) :
    (point J z).2 ^ 2 =
      (point J z).1 ^ 3 + (model J).a₄ * (point J z).1 +
        (model J).a₆ := by
  change (PeriodPair.derivWeierstrassP (periodPair J) z / 2) ^ 2 =
    PeriodPair.weierstrassP (periodPair J) z ^ 3 +
      (-(periodPair J).g₂ / 4) * PeriodPair.weierstrassP (periodPair J) z +
      (-(periodPair J).g₃ / 4)
  rw [div_pow, (periodPair J).derivWeierstrassP_sq z hz]
  ring

end StandardModularPeriodWeierstrass
end VasiuICM
