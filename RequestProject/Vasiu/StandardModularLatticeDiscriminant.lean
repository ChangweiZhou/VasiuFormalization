import Mathlib.Analysis.Complex.Polynomial.Basic
import RequestProject.Vasiu.StandardModularPeriodWeierstrass

/-!
# Nonvanishing of the lattice discriminant `g₂³ - 27 g₃²`

This module closes the analytic boundary recorded in
`StandardModularPeriodWeierstrass`: for **every** period pair `L` the classical
discriminant expression `g₂ ^ 3 - 27 * g₃ ^ 2` is nonzero, so the short
Weierstrass equation attached to the lattice is an elliptic curve.

The argument is a Riccati/ODE argument, not a contour-integration count.

Assume `g₂ ^ 3 - 27 * g₃ ^ 2 = 0` and put `e = ℘(ω₁ / 2)`.  The already proved
facts that `e` is a root of `4 t ^ 3 - g₂ t - g₃` and a *simple* one force
`g₂ = 3 e ^ 2`, `g₃ = e ^ 3` and `e ≠ 0`; the cubic then factors as
`4 (t - e) (t - r) ^ 2` with `r = -e / 2 ≠ 0` its double root.  By the local
order obstruction `weierstrassP_value_not_repeated_root`, the value `r` is
**never** attained by `℘` off the lattice, so

`h = ℘' / (℘ - r)`

is analytic on the connected open set `ℂ \ L.lattice`, satisfies
`h ^ 2 = 4 (℘ - e)` and, using `℘'' = 6 ℘ ^ 2 - g₂ / 2`, the Riccati equation
`h' = (h ^ 2 - a ^ 2) / 2` where `a ^ 2 = 12 r`.  Consequently
`u = (h - a) / (h + a)` is a nonvanishing solution of `u' = a u`, hence
`u z = C exp (a z)` with `C ≠ 0`.  Double periodicity of `u` then gives
`exp (a ω₁) = exp (a ω₂) = 1`, so `a ω₁` and `a ω₂` are integer multiples of
`2 π i`, contradicting the `ℝ`-linear independence of `ω₁` and `ω₂`.

The main results are:

* `deriv_derivWeierstrassP` — the second-derivative identity
  `℘'' = 6 ℘ ^ 2 - g₂ / 2` off the lattice;
* `lattice_delta_ne_zero` — `g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0`;
* `weierstrassP_halfPeriod_values_ne` — the three half-period branch values are
  pairwise distinct.
-/

namespace VasiuICM
namespace StandardModularLatticeDiscriminant

open Filter Set
open PeriodPair
open StandardModularPeriodWeierstrass
open scoped Topology

/-! ### The connected open complement of the lattice -/

lemma isOpen_compl_lattice (L : PeriodPair) : IsOpen ((L.lattice : Set ℂ)ᶜ) :=
  L.isClosed_lattice.isOpen_compl

lemma isConnected_compl_lattice (L : PeriodPair) : IsConnected ((L.lattice : Set ℂ)ᶜ) :=
  Set.Countable.isConnected_compl_of_one_lt_rank (E := ℂ) (by simp)
    (countable_of_Lindelof_of_discrete (X := L.lattice))

lemma halfPeriod_notMem_lattice (L : PeriodPair) : L.ω₁ / 2 ∉ L.lattice := by
  simpa [inv_mul_eq_div] using! L.ω₁_div_two_notMem_lattice

/-- `℘` is not locally constant at any point off the lattice. -/
theorem weierstrassP_not_locally_const {L : PeriodPair} {z₀ c : ℂ}
    (hz₀ : z₀ ∉ L.lattice) : ¬ (∀ᶠ z in 𝓝 z₀, ℘[L] z = c) := by
  intro h
  refine analyticOrder_sub_finite (L := L) (r := c) hz₀ ?_
  refine analyticOrderAt_eq_top.mpr ?_
  filter_upwards [h] with z hz
  simp [hz]

/-- `℘'` does not vanish identically off the lattice. -/
theorem exists_derivWeierstrassP_ne_zero (L : PeriodPair) :
    ∃ z ∉ L.lattice, ℘'[L] z ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hz₀ : L.ω₁ / 2 ∈ ((L.lattice : Set ℂ)ᶜ) := halfPeriod_notMem_lattice L
  have hdiff : DifferentiableOn ℂ ℘[L] ((L.lattice : Set ℂ)ᶜ) := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz).differentiableAt).differentiableWithinAt
  have hderiv : Set.EqOn (deriv ℘[L]) 0 ((L.lattice : Set ℂ)ᶜ) := by
    intro z hz
    simp [PeriodPair.deriv_weierstrassP, hcon z hz]
  have hconst : ∀ z ∈ ((L.lattice : Set ℂ)ᶜ), ℘[L] z = ℘[L] (L.ω₁ / 2) := fun z hz =>
    (isOpen_compl_lattice L).is_const_of_deriv_eq_zero
      (isConnected_compl_lattice L).isPreconnected hdiff hderiv hz hz₀
  refine weierstrassP_not_locally_const (L := L) (z₀ := L.ω₁ / 2)
    (c := ℘[L] (L.ω₁ / 2)) (halfPeriod_notMem_lattice L) ?_
  filter_upwards [(isOpen_compl_lattice L).mem_nhds hz₀] with z hz
  exact hconst z hz

/-! ### The second derivative of `℘` -/

/-- The classical second-order equation `℘'' = 6 ℘ ^ 2 - g₂ / 2`, off the
lattice. -/
theorem deriv_derivWeierstrassP {L : PeriodPair} {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have key : ∀ w ∈ ((L.lattice : Set ℂ)ᶜ),
      ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have h1 : HasDerivAt ℘[L] (℘'[L] w) w := by
      have h := ((L.analyticOnNhd_weierstrassP w hw).differentiableAt).hasDerivAt
      rwa [PeriodPair.deriv_weierstrassP] at h
    have h2 : HasDerivAt ℘'[L] (deriv ℘'[L] w) w :=
      ((L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
    have hS : HasDerivAt (fun z => ℘'[L] z ^ 2)
        (2 * ℘'[L] w * deriv ℘'[L] w) w := by
      have := h2.pow 2
      convert this using 1
      all_goals first | rfl | ring | (push_cast; ring) | (norm_num; ring) | (simp; ring) | norm_num | simp
    have hT : HasDerivAt (fun z => 4 * ℘[L] z ^ 3 - L.g₂ * ℘[L] z - L.g₃)
        ((12 * ℘[L] w ^ 2 - L.g₂) * ℘'[L] w) w := by
      have h3 := (((h1.pow 3).const_mul (4 : ℂ)).sub (h1.const_mul L.g₂)).sub_const L.g₃
      convert h3 using 1
      all_goals first | rfl | ring | (push_cast; ring) | (norm_num; ring) | (simp; ring) | norm_num | simp
    have heq : (fun z => ℘'[L] z ^ 2) =ᶠ[𝓝 w]
        (fun z => 4 * ℘[L] z ^ 3 - L.g₂ * ℘[L] z - L.g₃) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hw] with x hx
      exact L.derivWeierstrassP_sq x hx
    have hT' : HasDerivAt (fun z => ℘'[L] z ^ 2)
        ((12 * ℘[L] w ^ 2 - L.g₂) * ℘'[L] w) w := hT.congr_of_eventuallyEq heq
    have huniq := hS.unique hT'
    linear_combination huniq / 2
  by_contra hne
  have hGz : deriv ℘'[L] z - (6 * ℘[L] z ^ 2 - L.g₂ / 2) ≠ 0 := sub_ne_zero.mpr hne
  have hGanalytic : AnalyticAt ℂ
      (fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) z :=
    (L.analyticOnNhd_derivWeierstrassP.deriv z hz).sub
      ((analyticAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).pow 2)).sub
        analyticAt_const)
  have hnear : ∀ᶠ w in 𝓝 z,
      deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) ≠ 0 :=
    hGanalytic.continuousAt.eventually_ne hGz
  have hzero : ℘'[L] =ᶠ[𝓝 z] 0 := by
    filter_upwards [hnear, (isOpen_compl_lattice L).mem_nhds hz] with w hw hwU
    exact (mul_eq_zero.mp (key w hwU)).resolve_right hw
  have hall := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_compl_lattice L).isPreconnected hz hzero
  obtain ⟨w, hw, hwne⟩ := exists_derivWeierstrassP_ne_zero L
  exact hwne (hall hw)

/-! ### The Riccati contradiction -/

/-- The logarithmic-derivative function `h = ℘' / (℘ - r)`. -/
private noncomputable def ric (L : PeriodPair) (r : ℂ) : ℂ → ℂ :=
  fun z => ℘'[L] z / (℘[L] z - r)

/-- The Möbius transform `u = (h - a) / (h + a)` of the Riccati solution. -/
private noncomputable def ricU (L : PeriodPair) (r a : ℂ) : ℂ → ℂ :=
  fun z => (ric L r z - a) / (ric L r z + a)

/-- The exponentially normalized function `v = u * exp (-a z)`. -/
private noncomputable def ricV (L : PeriodPair) (r a : ℂ) : ℂ → ℂ :=
  fun z => ricU L r a z * Complex.exp (-(a * z))

/-- The degenerate configuration is impossible: no period pair can have a
Weierstrass cubic with a nonzero double root `r`. -/
theorem no_double_root (L : PeriodPair) (r a : ℂ) (hr : r ≠ 0) (ha2 : a ^ 2 = 12 * r)
    (hg₂ : L.g₂ = 12 * r ^ 2)
    (hval : ∀ z ∉ L.lattice, ℘[L] z ≠ r)
    (hsq : ∀ z ∉ L.lattice,
      ℘'[L] z ^ 2 = 4 * (℘[L] z + 2 * r) * (℘[L] z - r) ^ 2) : False := by
  have ha : a ≠ 0 := by
    intro h
    rw [h] at ha2
    simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true] at ha2
    exact hr (by linear_combination -ha2 / 12)
  have hden : ∀ w ∉ L.lattice, ℘[L] w - r ≠ 0 := fun w hw => sub_ne_zero.mpr (hval w hw)
  have hh2 : ∀ w ∉ L.lattice, ric L r w ^ 2 = 4 * (℘[L] w + 2 * r) := by
    intro w hw
    have hd := hden w hw
    simp only [ric, div_pow]
    rw [div_eq_iff (pow_ne_zero 2 hd)]
    linear_combination hsq w hw
  have hfac : ∀ w ∉ L.lattice,
      (ric L r w - a) * (ric L r w + a) = 4 * (℘[L] w - r) := by
    intro w hw
    linear_combination hh2 w hw - ha2
  have hsub_ne : ∀ w ∉ L.lattice, ric L r w - a ≠ 0 := by
    intro w hw h0
    have hf := hfac w hw
    rw [h0, zero_mul] at hf
    exact hden w hw (by linear_combination -hf / 4)
  have hadd_ne : ∀ w ∉ L.lattice, ric L r w + a ≠ 0 := by
    intro w hw h0
    have hf := hfac w hw
    rw [h0, mul_zero] at hf
    exact hden w hw (by linear_combination -hf / 4)
  have hu_ne : ∀ w ∉ L.lattice, ricU L r a w ≠ 0 := by
    intro w hw
    exact div_ne_zero (hsub_ne w hw) (hadd_ne w hw)
  have hderiv_h : ∀ w ∉ L.lattice, HasDerivAt (ric L r) (2 * (℘[L] w - r)) w := by
    intro w hw
    have h1 : HasDerivAt ℘[L] (℘'[L] w) w := by
      have h := ((L.analyticOnNhd_weierstrassP w hw).differentiableAt).hasDerivAt
      rwa [PeriodPair.deriv_weierstrassP] at h
    have h2 : HasDerivAt ℘'[L] (6 * ℘[L] w ^ 2 - L.g₂ / 2) w := by
      have h := ((L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
      rwa [deriv_derivWeierstrassP hw] at h
    have h3 : HasDerivAt (fun z => ℘[L] z - r) (℘'[L] w) w := h1.sub_const r
    have h4 := h2.div h3 (hden w hw)
    refine h4.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 (hden w hw)), hg₂]
    linear_combination -hsq w hw
  have hderiv_u : ∀ w ∉ L.lattice,
      HasDerivAt (ricU L r a) (a * ricU L r a w) w := by
    intro w hw
    have hA : HasDerivAt (fun z => ric L r z - a) (2 * (℘[L] w - r)) w :=
      (hderiv_h w hw).sub_const a
    have hB : HasDerivAt (fun z => ric L r z + a) (2 * (℘[L] w - r)) w :=
      (hderiv_h w hw).add_const a
    have h5 := hA.div hB (hadd_ne w hw)
    refine h5.congr_deriv ?_
    have hb := hadd_ne w hw
    have hcancel : a * ricU L r a w * (ric L r w + a) ^ 2 =
        a * ((ric L r w - a) * (ric L r w + a)) := by
      simp only [ricU]
      field_simp
    rw [div_eq_iff (pow_ne_zero 2 hb), hcancel, hfac w hw]
    ring
  have hderiv_v : ∀ w ∉ L.lattice, HasDerivAt (ricV L r a) 0 w := by
    intro w hw
    have hlin : HasDerivAt (fun z : ℂ => -(a * z)) (-a) w := by
      simpa using! ((hasDerivAt_id w).const_mul a).neg
    have hE : HasDerivAt (fun z : ℂ => Complex.exp (-(a * z)))
        (Complex.exp (-(a * w)) * (-a)) w := hlin.cexp
    have h6 := (hderiv_u w hw).mul hE
    refine h6.congr_deriv ?_
    ring
  have hconst : ∀ x ∉ L.lattice, ∀ y ∉ L.lattice, ricV L r a x = ricV L r a y := by
    intro x hx y hy
    exact (isOpen_compl_lattice L).is_const_of_deriv_eq_zero
      (isConnected_compl_lattice L).isPreconnected (fun w hw =>
        (hderiv_v w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hderiv_v w hw).deriv) hx hy
  have hz₀ : L.ω₁ / 2 ∉ L.lattice := halfPeriod_notMem_lattice L
  have key : ∀ l : L.lattice, Complex.exp (-(a * (l : ℂ))) = 1 := by
    intro l
    have hmem : L.ω₁ / 2 + (l : ℂ) ∉ L.lattice := by
      intro hmem
      exact hz₀ (by simpa using! sub_mem hmem l.2)
    have hper : ricU L r a (L.ω₁ / 2 + (l : ℂ)) = ricU L r a (L.ω₁ / 2) := by
      simp only [ricU, ric, L.weierstrassP_add_coe, L.derivWeierstrassP_add_coe]
    have h1 := hconst _ hmem _ hz₀
    simp only [ricV, hper] at h1
    have hexp : Complex.exp (-(a * (L.ω₁ / 2 + (l : ℂ)))) =
        Complex.exp (-(a * (L.ω₁ / 2))) * Complex.exp (-(a * (l : ℂ))) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [hexp] at h1
    have hne : ricU L r a (L.ω₁ / 2) * Complex.exp (-(a * (L.ω₁ / 2))) ≠ 0 :=
      mul_ne_zero (hu_ne _ hz₀) (Complex.exp_ne_zero _)
    have h2 : ricU L r a (L.ω₁ / 2) * Complex.exp (-(a * (L.ω₁ / 2))) *
        (Complex.exp (-(a * (l : ℂ))) - 1) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.mp h2).resolve_left hne
    linear_combination h3
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (key ⟨L.ω₁, L.ω₁_mem_lattice⟩)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (key ⟨L.ω₂, L.ω₂_mem_lattice⟩)
  simp only at hm hn
  have hlin : (n : ℝ) • L.ω₁ + (-(m : ℝ)) • L.ω₂ = 0 := by
    have hz : a * ((n : ℂ) * L.ω₁ - (m : ℂ) * L.ω₂) = 0 := by
      linear_combination (-(n : ℂ)) * hm + (m : ℂ) * hn
    have h3 : (n : ℂ) * L.ω₁ - (m : ℂ) * L.ω₂ = 0 :=
      (mul_eq_zero.mp hz).resolve_left ha
    simp only [Complex.real_smul]
    push_cast
    linear_combination h3
  have hpair := LinearIndependent.pair_iff.mp L.indep (n : ℝ) (-(m : ℝ)) hlin
  have hm0 : m = 0 := by
    have h := hpair.2
    simpa using! h
  have hω₁ : L.ω₁ = 0 := by
    rw [hm0] at hm
    simp only [Int.cast_zero, zero_mul, neg_eq_zero, mul_eq_zero] at hm
    exact hm.resolve_left ha
  have hfin := LinearIndependent.pair_iff.mp L.indep 1 0 (by simp [hω₁])
  exact one_ne_zero hfin.1

/-! ### The main nonvanishing theorem -/

/-- **Nonvanishing of the lattice discriminant.**  For every period pair the
classical expression `g₂ ^ 3 - 27 * g₃ ^ 2` is nonzero. -/
theorem lattice_delta_ne_zero (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  intro hΔ
  set e : ℂ := ℘[L] (L.ω₁ / 2) with he
  have hroot : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0 :=
    weierstrassP_first_halfPeriod_cubic_root L
  have hsimple : 12 * e ^ 2 - L.g₂ ≠ 0 :=
    weierstrassP_halfPeriod_cubic_root_simple L
  have hfactor : (L.g₂ - 3 * e ^ 2) * (L.g₂ - 12 * e ^ 2) ^ 2 = 0 := by
    linear_combination hΔ - 27 * (4 * e ^ 3 - L.g₂ * e + L.g₃) * hroot
  have h12 : L.g₂ - 12 * e ^ 2 ≠ 0 := fun h => hsimple (by linear_combination -h)
  have hg₂ : L.g₂ = 3 * e ^ 2 := by
    have h := (mul_eq_zero.mp hfactor).resolve_right (pow_ne_zero 2 h12)
    linear_combination h
  have hg₃ : L.g₃ = e ^ 3 := by
    rw [hg₂] at hroot
    linear_combination -hroot
  have he0 : e ≠ 0 := by
    intro h
    apply hsimple
    rw [hg₂, h]
    ring
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-6 * e : ℂ) (n := 2) two_pos
  refine no_double_root L (-e / 2) a ?_ ?_ ?_ ?_ ?_
  · intro h
    exact he0 (by linear_combination -2 * h)
  · rw [ha]; ring
  · rw [hg₂]; ring
  · intro z hz hcontra
    refine weierstrassP_value_not_repeated_root hz hcontra ?_ ?_
    · rw [hg₂, hg₃]; ring
    · rw [hg₂]; ring
  · intro z hz
    rw [L.derivWeierstrassP_sq z hz, hg₂, hg₃]
    ring

/-! ### Consequences -/

/-- The cubic `4 t ^ 3 - g₂ t - g₃` attached to a period pair has no repeated
root. -/
theorem cubic_no_repeated_root (L : PeriodPair) {t : ℂ}
    (hroot : 4 * t ^ 3 - L.g₂ * t - L.g₃ = 0) : 12 * t ^ 2 - L.g₂ ≠ 0 := by
  intro hderiv
  refine lattice_delta_ne_zero L ?_
  have hg₂ : L.g₂ = 12 * t ^ 2 := by linear_combination -hderiv
  have hg₃ : L.g₃ = -8 * t ^ 3 := by
    rw [hg₂] at hroot
    linear_combination -hroot
  rw [hg₂, hg₃]
  ring

/-- The short Weierstrass equation attached to a period pair is elliptic. -/
theorem periodPair_model_isElliptic (L : PeriodPair) :
    (WeierstrassCurve.mk 0 0 0 (-L.g₂ / 4) (-L.g₃ / 4) : WeierstrassCurve ℂ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : (WeierstrassCurve.mk 0 0 0 (-L.g₂ / 4) (-L.g₃ / 4) : WeierstrassCurve ℂ).Δ =
      L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact isUnit_iff_ne_zero.mpr (lattice_delta_ne_zero L)

end StandardModularLatticeDiscriminant
end VasiuICM
