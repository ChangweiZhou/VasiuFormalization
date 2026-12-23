import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import RequestProject.Vasiu.StandardModularLatticeDiscriminant

/-!
# The fibres of the Weierstrass `℘`-function

This module proves the classical *fibre theorem* for the Weierstrass
`℘`-function of a period lattice: off the lattice,

`℘ b = ℘ a ↔ b - a ∈ lattice ∨ b + a ∈ lattice`,

i.e. `℘` is exactly two-to-one on `ℂ / L` and identifies `z` with `-z`.

The usual proof counts zeros of `℘ - c` with the argument principle.  That
machinery is not available, so the proof here is an ODE-uniqueness argument
instead.  The second-order equation `℘'' = 6 ℘ ^ 2 - g₂ / 2`
(`StandardModularLatticeDiscriminant.deriv_derivWeierstrassP`) turns `℘` into
a solution of the first-order system `p' = (p₂, 6 p₁ ^ 2 - g₂ / 2)`, whose
vector field is polynomial and hence locally Lipschitz.  If
`℘ (a + t) = ℘ a` and `℘' (a + t) = ℘' a`, the two real trajectories
`s ↦ (℘ (a + s), ℘' (a + s))` and `s ↦ (℘ (a + t + s), ℘' (a + t + s))` have
the same initial condition, so they agree near `0`; the identity theorem then
propagates `℘ (· + t) = ℘` over the (connected) complement of the two shifted
lattices, and the pole of `℘` at `0` forces `t` to be a period.

Main results:

* `weierstrassP_translation_period` — if `℘` and `℘'` agree at `a` and `a + t`
  then `t` lies in the lattice;
* `weierstrassP_eq_iff` — the fibre theorem;
* `weierstrassP_halfPeriod_values_pairwise_ne` — the three half-period branch
  values `e₁, e₂, e₃` are pairwise distinct.
-/

namespace VasiuICM
namespace StandardModularWeierstrassFibre

open Filter Set Metric
open PeriodPair
open StandardModularLatticeDiscriminant
open scoped Topology NNReal

/-! ### The first-order system -/

/-- The polynomial vector field of the system `℘'' = 6 ℘ ^ 2 - g₂ / 2`. -/
private noncomputable def odeField (L : PeriodPair) : ℂ × ℂ → ℂ × ℂ :=
  fun p => (p.2, 6 * p.1 ^ 2 - L.g₂ / 2)

private lemma lipschitzOnWith_odeField (L : PeriodPair) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (1 + 12 * R)) (odeField L) (closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro p hp q hq
  have hK : ((Real.toNNReal (1 + 12 * R) : ℝ≥0) : ℝ) = 1 + 12 * R := by
    rw [Real.coe_toNNReal]
    positivity
  have hp1 : ‖p.1‖ ≤ R := le_trans (le_max_left _ _) (mem_closedBall_zero_iff.mp hp)
  have hq1 : ‖q.1‖ ≤ R := le_trans (le_max_left _ _) (mem_closedBall_zero_iff.mp hq)
  have hd1 : dist p.1 q.1 ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist p.2 q.2 ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  have hdist0 : (0 : ℝ) ≤ dist p q := dist_nonneg
  have hsecond : dist (6 * p.1 ^ 2 - L.g₂ / 2) (6 * q.1 ^ 2 - L.g₂ / 2) ≤
      12 * R * dist p q := by
    have hfac : (6 * p.1 ^ 2 - L.g₂ / 2) - (6 * q.1 ^ 2 - L.g₂ / 2) =
        6 * (p.1 + q.1) * (p.1 - q.1) := by ring
    rw [dist_eq_norm, hfac, norm_mul, norm_mul]
    have hsum : ‖p.1 + q.1‖ ≤ 2 * R := by
      calc ‖p.1 + q.1‖ ≤ ‖p.1‖ + ‖q.1‖ := norm_add_le _ _
        _ ≤ R + R := add_le_add hp1 hq1
        _ = 2 * R := by ring
    have hdiff : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [← dist_eq_norm]; exact hd1
    have hR6 : ‖(6 : ℂ)‖ = 6 := by simp
    rw [hR6]
    calc (6 : ℝ) * ‖p.1 + q.1‖ * ‖p.1 - q.1‖
        ≤ 6 * (2 * R) * dist p q := by
          have h0 : (0 : ℝ) ≤ ‖p.1 + q.1‖ := norm_nonneg _
          have h1 : (0 : ℝ) ≤ ‖p.1 - q.1‖ := norm_nonneg _
          nlinarith [norm_nonneg (p.1 - q.1)]
      _ = 12 * R * dist p q := by ring
  rw [Prod.dist_eq, hK]
  refine max_le ?_ ?_
  · calc dist p.2 q.2 ≤ dist p q := hd2
      _ ≤ (1 + 12 * R) * dist p q := by nlinarith
  · calc dist (6 * p.1 ^ 2 - L.g₂ / 2) (6 * q.1 ^ 2 - L.g₂ / 2)
        ≤ 12 * R * dist p q := hsecond
      _ ≤ (1 + 12 * R) * dist p q := by nlinarith

/-- The trajectory of `℘` through `a` along the real direction. -/
private noncomputable def traj (L : PeriodPair) (a : ℂ) : ℝ → ℂ × ℂ :=
  fun s => (℘[L] (a + (s : ℂ)), ℘'[L] (a + (s : ℂ)))

private lemma hasDerivAt_traj (L : PeriodPair) {a : ℂ} {s : ℝ}
    (h : a + (s : ℂ) ∉ L.lattice) :
    HasDerivAt (traj L a) (odeField L (traj L a s)) s := by
  have hline : HasDerivAt (fun s : ℝ => a + (s : ℂ)) 1 s := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := s)).const_add a
  have h1 : HasDerivAt ℘[L] (℘'[L] (a + (s : ℂ))) (a + (s : ℂ)) := by
    have hh := ((L.analyticOnNhd_weierstrassP _ h).differentiableAt).hasDerivAt
    rwa [PeriodPair.deriv_weierstrassP] at hh
  have h2 : HasDerivAt ℘'[L] (6 * ℘[L] (a + (s : ℂ)) ^ 2 - L.g₂ / 2) (a + (s : ℂ)) := by
    have hh := ((L.analyticOnNhd_derivWeierstrassP _ h).differentiableAt).hasDerivAt
    rwa [deriv_derivWeierstrassP h] at hh
  have c1 : HasDerivAt (fun s : ℝ => ℘[L] (a + (s : ℂ))) (℘'[L] (a + (s : ℂ))) s := by
    simpa [Function.comp] using! (h1.scomp s hline)
  have c2 : HasDerivAt (fun s : ℝ => ℘'[L] (a + (s : ℂ)))
      (6 * ℘[L] (a + (s : ℂ)) ^ 2 - L.g₂ / 2) s := by
    simpa [Function.comp] using! (h2.scomp s hline)
  exact c1.prodMk c2

private lemma eventually_traj (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) {R : ℝ}
    (hR : ‖traj L a 0‖ < R) :
    ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      HasDerivAt (traj L a) (odeField L (traj L a s)) s ∧
        traj L a s ∈ closedBall (0 : ℂ × ℂ) R := by
  have ha0 : a + ((0 : ℝ) : ℂ) ∉ L.lattice := by simpa using! ha
  have hoff : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), a + (s : ℂ) ∉ L.lattice := by
    have hcont : Continuous fun s : ℝ => a + (s : ℂ) := by fun_prop
    have hopen : IsOpen ((fun s : ℝ => a + (s : ℂ)) ⁻¹' ((L.lattice : Set ℂ)ᶜ)) :=
      (isOpen_compl_lattice L).preimage hcont
    have hmem : (0 : ℝ) ∈ (fun s : ℝ => a + (s : ℂ)) ⁻¹' ((L.lattice : Set ℂ)ᶜ) := ha0
    filter_upwards [hopen.mem_nhds hmem] with s hs using hs
  have hcontTraj : ContinuousAt (fun s : ℝ => ‖traj L a s‖) 0 :=
    ((hasDerivAt_traj L (a := a) (s := 0) ha0).continuousAt).norm
  have hball : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ‖traj L a s‖ ≤ R :=
    (hcontTraj.eventually_lt_const hR).mono fun s hs => le_of_lt hs
  filter_upwards [hoff, hball] with s hs hs'
  exact ⟨hasDerivAt_traj L hs, mem_closedBall_zero_iff.mpr hs'⟩

/-! ### Local uniqueness -/

/-- If `℘` and `℘'` take the same values at `a` and at `a + t`, then `℘` is
translation invariant under `t` near `a`, along the real direction. -/
private lemma traj_eventuallyEq (L : PeriodPair) {a t : ℂ}
    (ha : a ∉ L.lattice) (hat : a + t ∉ L.lattice)
    (h0 : ℘[L] (a + t) = ℘[L] a) (h1 : ℘'[L] (a + t) = ℘'[L] a) :
    traj L a =ᶠ[𝓝 (0 : ℝ)] traj L (a + t) := by
  set R : ℝ := ‖traj L a 0‖ + ‖traj L (a + t) 0‖ + 1 with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hRa : ‖traj L a 0‖ < R := by
    have : (0 : ℝ) ≤ ‖traj L (a + t) 0‖ := norm_nonneg _
    simp only [hRdef]
    linarith
  have hRb : ‖traj L (a + t) 0‖ < R := by
    have : (0 : ℝ) ≤ ‖traj L a 0‖ := norm_nonneg _
    simp only [hRdef]
    linarith
  refine ODE_solution_unique_of_eventually
    (v := fun _ => odeField L) (s := fun _ => closedBall (0 : ℂ × ℂ) R)
    (K := Real.toNNReal (1 + 12 * R))
    (Filter.Eventually.of_forall fun _ => lipschitzOnWith_odeField L hR0)
    (eventually_traj L ha hRa) (eventually_traj L hat hRb) ?_
  simp only [traj, Complex.ofReal_zero, add_zero, h0, h1]

/-- The translated `℘` agrees with `℘` in a full complex neighbourhood of `a`. -/
private lemma weierstrassP_translate_eventuallyEq (L : PeriodPair) {a t : ℂ}
    (ha : a ∉ L.lattice) (hat : a + t ∉ L.lattice)
    (h0 : ℘[L] (a + t) = ℘[L] a) (h1 : ℘'[L] (a + t) = ℘'[L] a) :
    ∀ᶠ z in 𝓝 a, ℘[L] (z + t) - ℘[L] z = 0 := by
  have hreal : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      ℘[L] (a + (s : ℂ) + t) - ℘[L] (a + (s : ℂ)) = 0 := by
    filter_upwards [traj_eventuallyEq L ha hat h0 h1] with s hs
    have hfst := congrArg Prod.fst hs
    simp only [traj] at hfst
    rw [show a + (s : ℂ) + t = a + t + (s : ℂ) by ring, ← hfst]
    ring
  have hinner : AnalyticAt ℂ (fun z : ℂ => z + t) a := analyticAt_id.add analyticAt_const
  have hanalytic : AnalyticAt ℂ (fun z => ℘[L] (z + t) - ℘[L] z) a := by
    have hA : AnalyticAt ℂ (fun z : ℂ => ℘[L] (z + t)) a :=
      (L.analyticOnNhd_weierstrassP _ hat).comp_of_eq' hinner rfl
    exact hA.sub (L.analyticOnNhd_weierstrassP _ ha)
  rcases hanalytic.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · exact hz
  · exfalso
    have hc : Tendsto (fun s : ℝ => a + (s : ℂ)) (𝓝 (0 : ℝ)) (𝓝 a) := by
      have hcont : Continuous fun s : ℝ => a + (s : ℂ) := by fun_prop
      simpa using! hcont.tendsto 0
    have htend : Tendsto (fun s : ℝ => a + (s : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hc.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [mem_compl_iff, mem_singleton_iff]
      intro hcon
      refine hs ?_
      have hs0 : (s : ℂ) = 0 := by linear_combination hcon
      exact_mod_cast hs0
    have hne : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ),
        ℘[L] (a + (s : ℂ) + t) - ℘[L] (a + (s : ℂ)) ≠ 0 := htend.eventually hz
    have hzero : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ),
        ℘[L] (a + (s : ℂ) + t) - ℘[L] (a + (s : ℂ)) = 0 :=
      nhdsWithin_le_nhds hreal
    obtain ⟨s, hs1, hs2⟩ := (hne.and hzero).exists
    exact hs1 hs2

/-! ### Globalization: a translation symmetry is a period -/

private lemma isOpen_translationDomain (L : PeriodPair) (t : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ z + t ∉ L.lattice} := by
  have h1 : IsOpen ((L.lattice : Set ℂ)ᶜ) := isOpen_compl_lattice L
  have h2 : IsOpen ((fun z : ℂ => z + t) ⁻¹' ((L.lattice : Set ℂ)ᶜ)) :=
    h1.preimage (by fun_prop)
  exact h1.inter h2

private lemma isConnected_translationDomain (L : PeriodPair) (t : ℂ) :
    IsConnected {z : ℂ | z ∉ L.lattice ∧ z + t ∉ L.lattice} := by
  have hcount : (L.lattice : Set ℂ).Countable :=
    countable_of_Lindelof_of_discrete (X := L.lattice)
  have hcount' : ((fun z : ℂ => z + t) ⁻¹' (L.lattice : Set ℂ)).Countable :=
    hcount.preimage (fun x y hxy => by simpa using! hxy)
  have hset : {z : ℂ | z ∉ L.lattice ∧ z + t ∉ L.lattice} =
      ((L.lattice : Set ℂ) ∪ ((fun z : ℂ => z + t) ⁻¹' (L.lattice : Set ℂ)))ᶜ := by
    ext z
    simp
  rw [hset]
  exact Set.Countable.isConnected_compl_of_one_lt_rank (E := ℂ) (by simp)
    (hcount.union hcount')

/-- If `℘` and `℘'` agree at `a` and `a + t`, then `t` is a period, i.e. a
lattice point. -/
theorem weierstrassP_translation_period (L : PeriodPair) {a t : ℂ}
    (ha : a ∉ L.lattice) (hat : a + t ∉ L.lattice)
    (h0 : ℘[L] (a + t) = ℘[L] a) (h1 : ℘'[L] (a + t) = ℘'[L] a) :
    t ∈ L.lattice := by
  by_contra ht
  -- the difference vanishes on the whole connected domain
  set V : Set ℂ := {z : ℂ | z ∉ L.lattice ∧ z + t ∉ L.lattice} with hV
  have haV : a ∈ V := ⟨ha, hat⟩
  have hanalytic : AnalyticOnNhd ℂ (fun z => ℘[L] (z + t) - ℘[L] z) V := by
    intro z hz
    have hinner : AnalyticAt ℂ (fun z : ℂ => z + t) z := analyticAt_id.add analyticAt_const
    have hA : AnalyticAt ℂ (fun z : ℂ => ℘[L] (z + t)) z :=
      (L.analyticOnNhd_weierstrassP _ hz.2).comp_of_eq' hinner rfl
    exact hA.sub (L.analyticOnNhd_weierstrassP _ hz.1)
  have hlocal : (fun z => ℘[L] (z + t) - ℘[L] z) =ᶠ[𝓝 a] 0 := by
    filter_upwards [weierstrassP_translate_eventuallyEq L ha hat h0 h1] with z hz
    exact hz
  have hglobal : Set.EqOn (fun z => ℘[L] (z + t) - ℘[L] z) 0 V :=
    hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isConnected_translationDomain L t).isPreconnected haV hlocal
  -- near the origin, `℘` agrees with an analytic function, contradicting its pole
  have hmt : -t ∉ L.lattice := fun h => ht (by simpa using! neg_mem h)
  have hnear : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ℘[L] w = ℘[L] (w - t) := by
    have h1' : ∀ᶠ w in 𝓝 (0 : ℂ), w - t ∉ L.lattice := by
      have hopen : IsOpen ((fun w : ℂ => w - t) ⁻¹' ((L.lattice : Set ℂ)ᶜ)) :=
        (isOpen_compl_lattice L).preimage (by fun_prop)
      have hmem : (0 : ℂ) ∈ (fun w : ℂ => w - t) ⁻¹' ((L.lattice : Set ℂ)ᶜ) := by
        simpa using! hmt
      filter_upwards [hopen.mem_nhds hmem] with w hw using hw
    have h2' : ∀ᶠ w in 𝓝 (0 : ℂ), w ∉ (L.lattice : Set ℂ) \ {0} := by
      filter_upwards [L.compl_lattice_diff_singleton_mem_nhds 0] with w hw using hw
    filter_upwards [nhdsWithin_le_nhds h1', nhdsWithin_le_nhds h2',
      self_mem_nhdsWithin] with w hw1 hw2 hw3
    have hw0 : w ≠ 0 := hw3
    have hwlat : w ∉ L.lattice := fun h => hw2 ⟨h, hw0⟩
    have hmem : w - t ∈ V := ⟨hw1, by simpa using! hwlat⟩
    have := hglobal hmem
    simp only [Pi.zero_apply, sub_add_cancel] at this
    linear_combination this
  have horder : meromorphicOrderAt ℘[L] 0 = meromorphicOrderAt (fun w => ℘[L] (w - t)) 0 :=
    meromorphicOrderAt_congr (by filter_upwards [hnear] with w hw using hw)
  have hanalytic0 : AnalyticAt ℂ (fun w : ℂ => ℘[L] (w - t)) 0 := by
    have hinner : AnalyticAt ℂ (fun w : ℂ => w - t) 0 := analyticAt_id.sub analyticAt_const
    exact (L.analyticOnNhd_weierstrassP _ hmt).comp_of_eq' hinner (by ring)
  have hnonneg : 0 ≤ meromorphicOrderAt (fun w : ℂ => ℘[L] (w - t)) 0 :=
    AnalyticAt.meromorphicOrderAt_nonneg hanalytic0
  rw [L.order_weierstrassP 0 (Submodule.zero_mem _)] at horder
  rw [← horder] at hnonneg
  exact absurd hnonneg (by decide)

/-! ### The fibre theorem -/

/-- **The fibre theorem for `℘`.**  Off the lattice, `℘` takes the same value
at `a` and `b` exactly when `b ≡ a` or `b ≡ -a` modulo the lattice. -/
theorem weierstrassP_eq_iff (L : PeriodPair) {a b : ℂ}
    (ha : a ∉ L.lattice) (hb : b ∉ L.lattice) :
    ℘[L] b = ℘[L] a ↔ (b - a ∈ L.lattice ∨ b + a ∈ L.lattice) := by
  constructor
  · intro hval
    have hsq : ℘'[L] b ^ 2 = ℘'[L] a ^ 2 := by
      rw [L.derivWeierstrassP_sq b hb, L.derivWeierstrassP_sq a ha, hval]
    have hcases : ℘'[L] b = ℘'[L] a ∨ ℘'[L] b = -℘'[L] a := by
      have hfac : (℘'[L] b - ℘'[L] a) * (℘'[L] b + ℘'[L] a) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    rcases hcases with hd | hd
    · left
      have hat : a + (b - a) ∉ L.lattice := by simpa using! hb
      refine weierstrassP_translation_period L ha hat ?_ ?_
      · simpa using! hval
      · simpa using! hd
    · right
      -- use `-b` instead
      have hnb : -b ∉ L.lattice := fun h => hb (by simpa using! neg_mem h)
      have hat : a + (-b - a) ∉ L.lattice := by simpa using! hnb
      have h0 : ℘[L] (a + (-b - a)) = ℘[L] a := by
        simpa [L.weierstrassP_neg b] using! hval
      have h1 : ℘'[L] (a + (-b - a)) = ℘'[L] a := by
        have hneg := L.derivWeierstrassP_neg b
        have : ℘'[L] (-b) = ℘'[L] a := by rw [hneg, hd]; ring
        simpa using! this
      have hmem := weierstrassP_translation_period L ha hat h0 h1
      have hneg : -(b + a) ∈ L.lattice := by
        have he : -b - a = -(b + a) := by ring
        rwa [he] at hmem
      simpa using! neg_mem hneg
  · rintro (h | h)
    · have hcoe : a + ((⟨b - a, h⟩ : L.lattice) : ℂ) = b := by
        show a + (b - a) = b
        ring
      have h' := L.weierstrassP_add_coe a ⟨b - a, h⟩
      rwa [hcoe] at h'
    · have hcoe : (-a) + ((⟨b + a, h⟩ : L.lattice) : ℂ) = b := by
        show -a + (b + a) = b
        ring
      have h' := L.weierstrassP_add_coe (-a) ⟨b + a, h⟩
      rw [hcoe, L.weierstrassP_neg] at h'
      exact h'

/-! ### Separation of the branch values -/

private lemma half_sum_notMem (L : PeriodPair) : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
  intro hmem
  have hmem' : (1 / 2 : ℚ) * L.ω₁ + (1 / 2 : ℚ) * L.ω₂ ∈ L.lattice := by
    convert hmem using 1
    push_cast
    ring
  have hden := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).mp hmem'
  norm_num at hden

private lemma half_difference_notMem (L : PeriodPair) : (L.ω₁ - L.ω₂) / 2 ∉ L.lattice := by
  intro hmem
  have hmem' : (1 / 2 : ℚ) * L.ω₁ + (-1 / 2 : ℚ) * L.ω₂ ∈ L.lattice := by
    convert hmem using 1
    push_cast
    ring
  have hden := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).mp hmem'
  norm_num at hden

/-- The three half-period branch values of `℘` are pairwise distinct. -/
theorem weierstrassP_halfPeriod_values_pairwise_ne (L : PeriodPair) :
    ℘[L] (L.ω₁ / 2) ≠ ℘[L] (L.ω₂ / 2) ∧
      ℘[L] (L.ω₁ / 2) ≠ ℘[L] ((L.ω₁ + L.ω₂) / 2) ∧
      ℘[L] (L.ω₂ / 2) ≠ ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
  have h1 : L.ω₁ / 2 ∉ L.lattice := halfPeriod_notMem_lattice L
  have h2 : L.ω₂ / 2 ∉ L.lattice := by
    simpa [inv_mul_eq_div] using! L.ω₂_div_two_notMem_lattice
  have h3 : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := half_sum_notMem L
  refine ⟨?_, ?_, ?_⟩
  · intro hval
    rcases (weierstrassP_eq_iff L h2 h1).mp hval with h | h
    · refine half_difference_notMem L ?_
      have he : L.ω₁ / 2 - L.ω₂ / 2 = (L.ω₁ - L.ω₂) / 2 := by ring
      rwa [he] at h
    · refine half_sum_notMem L ?_
      have he : L.ω₁ / 2 + L.ω₂ / 2 = (L.ω₁ + L.ω₂) / 2 := by ring
      rwa [he] at h
  · intro hval
    rcases (weierstrassP_eq_iff L h3 h1).mp hval with h | h
    · refine h2 ?_
      have he : L.ω₁ / 2 - (L.ω₁ + L.ω₂) / 2 = -(L.ω₂ / 2) := by ring
      rw [he] at h
      simpa using! neg_mem h
    · refine h2 ?_
      have he : L.ω₁ / 2 + (L.ω₁ + L.ω₂) / 2 = L.ω₂ / 2 + L.ω₁ := by ring
      rw [he] at h
      simpa using! sub_mem h L.ω₁_mem_lattice
  · intro hval
    rcases (weierstrassP_eq_iff L h3 h2).mp hval with h | h
    · refine h1 ?_
      have he : L.ω₂ / 2 - (L.ω₁ + L.ω₂) / 2 = -(L.ω₁ / 2) := by ring
      rw [he] at h
      simpa using! neg_mem h
    · refine h1 ?_
      have he : L.ω₂ / 2 + (L.ω₁ + L.ω₂) / 2 = L.ω₁ / 2 + L.ω₂ := by ring
      rw [he] at h
      simpa using! sub_mem h L.ω₂_mem_lattice

/-! ### The zeros of `℘'` -/

/-- Off the lattice, `℘'` vanishes exactly at the half-periods. -/
theorem derivWeierstrassP_eq_zero_iff (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ z + z ∈ L.lattice := by
  constructor
  · intro hzero
    have hnz : -z ∉ L.lattice := fun h => hz (by simpa using! neg_mem h)
    have hat : -z + (z + z) ∉ L.lattice := by simpa [show -z + (z + z) = z by ring] using! hz
    have h0 : ℘[L] (-z + (z + z)) = ℘[L] (-z) := by
      rw [show -z + (z + z) = z by ring, L.weierstrassP_neg]
    have h1 : ℘'[L] (-z + (z + z)) = ℘'[L] (-z) := by
      rw [show -z + (z + z) = z by ring, L.derivWeierstrassP_neg, hzero, neg_zero]
    exact weierstrassP_translation_period L hnz hat h0 h1
  · intro hmem
    have hperiod := L.derivWeierstrassP_add_coe (-z) ⟨z + z, hmem⟩
    have hcoe : (-z) + ((⟨z + z, hmem⟩ : L.lattice) : ℂ) = z := by
      show -z + (z + z) = z
      ring
    rw [hcoe, L.derivWeierstrassP_neg] at hperiod
    linear_combination hperiod / 2

/-! ### Separation of the three-division values -/

private lemma rat_combination_notMem (L : PeriodPair) {α β : ℚ}
    (h : ¬ ((α.den = 1) ∧ (β.den = 1))) :
    ((α : ℂ) * L.ω₁ + (β : ℂ) * L.ω₂) ∉ L.lattice := by
  intro hmem
  exact h ((L.mul_ω₁_add_mul_ω₂_mem_lattice (α := α) (β := β)).mp hmem)

/-- The first three-division point is not a lattice point. -/
theorem thirdPeriod_one_notMem (L : PeriodPair) : L.ω₁ / 3 ∉ L.lattice := by
  have := rat_combination_notMem L (α := 1 / 3) (β := 0) (by norm_num)
  intro hmem
  refine this ?_
  have he : ((1 / 3 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ = L.ω₁ / 3 := by
    push_cast
    ring
  rwa [he]

/-- The second three-division point is not a lattice point. -/
theorem thirdPeriod_two_notMem (L : PeriodPair) : L.ω₂ / 3 ∉ L.lattice := by
  have := rat_combination_notMem L (α := 0) (β := 1 / 3) (by norm_num)
  intro hmem
  refine this ?_
  have he : ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 3 : ℚ) : ℂ) * L.ω₂ = L.ω₂ / 3 := by
    push_cast
    ring
  rwa [he]

/-- **The two basic three-division points have distinct `℘`-values.**  This is
the input needed to attach a full level-three basis, with distinct
`X`-coordinates, to a complex period lattice. -/
theorem weierstrassP_thirdPeriod_values_ne (L : PeriodPair) :
    ℘[L] (L.ω₁ / 3) ≠ ℘[L] (L.ω₂ / 3) := by
  intro hval
  rcases (weierstrassP_eq_iff L (thirdPeriod_two_notMem L) (thirdPeriod_one_notMem L)).mp hval
    with h | h
  · refine rat_combination_notMem L (α := 1 / 3) (β := -1 / 3) (by norm_num) ?_
    have he : ((1 / 3 : ℚ) : ℂ) * L.ω₁ + ((-1 / 3 : ℚ) : ℂ) * L.ω₂ =
        L.ω₁ / 3 - L.ω₂ / 3 := by
      push_cast
      ring
    rwa [he]
  · refine rat_combination_notMem L (α := 1 / 3) (β := 1 / 3) (by norm_num) ?_
    have he : ((1 / 3 : ℚ) : ℂ) * L.ω₁ + ((1 / 3 : ℚ) : ℂ) * L.ω₂ =
        L.ω₁ / 3 + L.ω₂ / 3 := by
      push_cast
      ring
    rwa [he]

end StandardModularWeierstrassFibre
end VasiuICM
