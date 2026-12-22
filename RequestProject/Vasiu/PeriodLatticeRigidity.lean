import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-!
# Rigidity of a complex period lattice: `(g₂, g₃)` determines the lattice

This module closes the injectivity half of the comparison between complex period
lattices and complex Weierstrass models: two period lattices with the same
Weierstrass invariants `g₂` and `g₃` are **equal**.

The classical proof compares Laurent expansions at the origin.  The proof here
replaces the coefficient recursion by a single order argument on the *first-order*
Weierstrass equation, which already contains both invariants.

Write `℘[L] z = pReg L z + z⁻²`, where `pReg L = ℘[L - 0]` is the lattice sum with
the pole term removed; it is analytic at the origin and vanishes there, and
similarly `℘'[L] z = pRegDeriv L z - 2 z⁻³`.  Subtracting the two relations
`℘'² = 4℘³ - g₂℘ - g₃` for `L` and `K` and clearing the pole gives `key_identity`:

`z⁴ (a - b)(a + b) - 4z (a - b) = (A - B)(12 + 12 z² (A + B) + z⁴ (4(A² + AB + B²) - g₂))`,

where `A = pReg L`, `B = pReg K`, `a = pRegDeriv L`, `b = pRegDeriv K`.  If the
analytic function `w = A - B` were not identically zero near `0`, it would factor
as `w = zⁿ g` with `g 0 ≠ 0` and `n ≥ 1`; dividing the identity by `zⁿ` and letting
`z → 0` leaves `-(4n + 12) g 0 = 0`, which is impossible.  Hence `℘[L] = ℘[K]` near
the origin, then on the whole connected complement of the two lattices by the
identity theorem, and finally the pole sets — that is, the lattices — coincide.

Main results:

* `pReg_eventuallyEq` — the analytic parts agree near the origin;
* `weierstrassP_eqOn_of_invariants_eq` — `℘[L] = ℘[K]` off the two lattices;
* `lattice_eq_of_invariants_eq` — `g₂` and `g₃` determine the period lattice;
* `scalePair` — the period pair scaled by a nonzero complex number, and
  `variableChange_short` — a variable change between two short Weierstrass models is a
  pure scaling.  These two feed the homothety form of the rigidity theorem.
-/

namespace VasiuICM
namespace PeriodLatticeRigidity

open Filter Set Metric PeriodPair
open scoped Topology

/-- The analytic part of `℘` at the origin: `℘[L] z - z⁻²`. -/
noncomputable abbrev pReg (L : PeriodPair) : ℂ → ℂ := ℘[L - (0 : ℂ)]

/-- The analytic part of `℘'` at the origin: `℘'[L] z + 2 z⁻³`. -/
noncomputable abbrev pRegDeriv (L : PeriodPair) : ℂ → ℂ := ℘'[L - (0 : ℂ)]

variable (L : PeriodPair)

lemma weierstrassP_eq_pReg_add (z : ℂ) : ℘[L] z = pReg L z + 1 / z ^ 2 := by
  have h := L.weierstrassPExcept_add ⟨0, Submodule.zero_mem _⟩ z
  simpa using! h.symm

lemma derivWeierstrassP_eq_pRegDeriv_sub (z : ℂ) : ℘'[L] z = pRegDeriv L z - 2 / z ^ 3 := by
  have h := L.derivWeierstrassPExcept_sub ⟨0, Submodule.zero_mem _⟩ z
  simpa using! h.symm

@[simp] lemma pReg_zero : pReg L 0 = 0 := L.weierstrassPExcept_zero 0

@[simp] lemma pRegDeriv_zero : pRegDeriv L 0 = 0 := L.derivWeierstrassPExcept_zero_zero

lemma analyticAt_pReg {z : ℂ} (hz : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ) :
    AnalyticAt ℂ (pReg L) z := L.analyticOnNhd_weierstrassPExcept 0 z hz

lemma analyticAt_pRegDeriv {z : ℂ} (hz : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ) :
    AnalyticAt ℂ (pRegDeriv L) z := L.analyticOnNhd_derivWeierstrassPExcept 0 z hz

lemma hasDerivAt_pReg {z : ℂ} (hz : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ) :
    HasDerivAt (pReg L) (pRegDeriv L z) z := by
  have hd := (analyticAt_pReg L hz).differentiableAt.hasDerivAt
  rwa [L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz] at hd

lemma compl_lattice_diff_zero_mem_nhds : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
  L.compl_lattice_diff_singleton_mem_nhds 0

/-- The cleared first-order comparison identity between two period lattices with the same
Weierstrass invariants. -/
lemma key_identity (L K : PeriodPair) (h₂ : L.g₂ = K.g₂) (h₃ : L.g₃ = K.g₃) {z : ℂ}
    (hz0 : z ≠ 0) (hzL : z ∉ L.lattice) (hzK : z ∉ K.lattice) :
    z ^ 4 * (pRegDeriv L z - pRegDeriv K z) * (pRegDeriv L z + pRegDeriv K z)
        - 4 * z * (pRegDeriv L z - pRegDeriv K z)
      = (pReg L z - pReg K z) *
          (12 + 12 * z ^ 2 * (pReg L z + pReg K z)
            + z ^ 4 * (4 * (pReg L z ^ 2 + pReg L z * pReg K z + pReg K z ^ 2) - L.g₂)) := by
  have hL := L.derivWeierstrassP_sq z hzL
  have hK := K.derivWeierstrassP_sq z hzK
  rw [weierstrassP_eq_pReg_add, derivWeierstrassP_eq_pRegDeriv_sub] at hL
  rw [weierstrassP_eq_pReg_add, derivWeierstrassP_eq_pRegDeriv_sub, ← h₂, ← h₃] at hK
  have hz3 : z ^ 3 ≠ 0 := pow_ne_zero _ hz0
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero _ hz0
  field_simp at hL hK
  refine mul_left_cancel₀ hz2 ?_
  linear_combination hL - hK




/-- Two period lattices with the same Weierstrass invariants have the same analytic part
near the origin. -/
theorem pReg_eventuallyEq (L K : PeriodPair) (h₂ : L.g₂ = K.g₂) (h₃ : L.g₃ = K.g₃) :
    ∀ᶠ z in 𝓝 (0 : ℂ), pReg L z = pReg K z := by
  by_contra hcon
  have hmem0L : (0 : ℂ) ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := by simp
  have hmem0K : (0 : ℂ) ∈ ((K.lattice : Set ℂ) \ {0})ᶜ := by simp
  have hwA : AnalyticAt ℂ (fun z => pReg L z - pReg K z) 0 :=
    (analyticAt_pReg L hmem0L).sub (analyticAt_pReg K hmem0K)
  have hne : analyticOrderAt (fun z => pReg L z - pReg K z) 0 ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    exact hcon (h.mono fun z hz => sub_eq_zero.mp hz)
  obtain ⟨g, hg, hg0, hfac⟩ := hwA.analyticOrderAt_ne_top.1 hne
  have hN : analyticOrderNatAt (fun z => pReg L z - pReg K z) 0 ≠ 0 := by
    intro h0
    rw [h0] at hfac
    have h1 := hfac.self_of_nhds
    simp at h1
    exact hg0 h1.symm
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [hm] at hfac
  have hfac' : ∀ᶠ z in 𝓝 (0 : ℂ), pReg L z - pReg K z = z ^ (m + 1) * g z := by
    filter_upwards [hfac] with z hz
    simpa using! hz
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ),
      pRegDeriv L z - pRegDeriv K z = (m + 1 : ℂ) * z ^ m * g z + z ^ (m + 1) * deriv g z := by
    have h1 : deriv (fun z => pReg L z - pReg K z) =ᶠ[𝓝 (0 : ℂ)]
        deriv (fun z : ℂ => (z - 0) ^ (m + 1) • g z) := hfac.deriv
    filter_upwards [h1, compl_lattice_diff_zero_mem_nhds L, compl_lattice_diff_zero_mem_nhds K,
      hg.eventually_analyticAt] with z hz hzL hzK hzg
    have hleft : deriv (fun z => pReg L z - pReg K z) z = pRegDeriv L z - pRegDeriv K z :=
      ((hasDerivAt_pReg L hzL).sub (hasDerivAt_pReg K hzK)).deriv
    have hright : deriv (fun z : ℂ => (z - 0) ^ (m + 1) • g z) z
        = (m + 1 : ℂ) * z ^ m * g z + z ^ (m + 1) * deriv g z := by
      have hpow : HasDerivAt (fun z : ℂ => z ^ (m + 1)) ((m + 1 : ℂ) * z ^ m) z := by
        simpa using! hasDerivAt_pow (m + 1) z
      have := (hpow.mul hzg.differentiableAt.hasDerivAt).deriv
      simpa [mul_comm] using! this
    rw [← hleft, hz, hright]
  -- the rescaled comparison function
  set G : ℂ → ℂ := fun z => (m + 1 : ℂ) * g z + z * deriv g z with hGdef
  set C : ℂ → ℂ := fun z => 12 + 12 * z ^ 2 * (pReg L z + pReg K z)
      + z ^ 4 * (4 * (pReg L z ^ 2 + pReg L z * pReg K z + pReg K z ^ 2) - L.g₂) with hCdef
  set Phi : ℂ → ℂ := fun z =>
    z ^ 3 * G z * (pRegDeriv L z + pRegDeriv K z) - 4 * G z - g z * C z with hPhidef
  have hPhizero : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Phi z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hfac', nhdsWithin_le_nhds hd,
      nhdsWithin_le_nhds (compl_lattice_diff_zero_mem_nhds L),
      nhdsWithin_le_nhds (compl_lattice_diff_zero_mem_nhds K),
      self_mem_nhdsWithin] with z hz1 hz2 hzL hzK hz0
    have hz0' : z ≠ 0 := hz0
    have hzL' : z ∉ L.lattice := fun h => hzL ⟨h, hz0'⟩
    have hzK' : z ∉ K.lattice := fun h => hzK ⟨h, hz0'⟩
    have hkey := key_identity L K h₂ h₃ hz0' hzL' hzK'
    have hpow : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hz0'
    refine mul_left_cancel₀ hpow ?_
    rw [mul_zero]
    simp only [hPhidef, hGdef, hCdef]
    linear_combination hkey
      - (z ^ 4 * (pRegDeriv L z + pRegDeriv K z) - 4 * z) * hz2
      + (12 + 12 * z ^ 2 * (pReg L z + pReg K z)
          + z ^ 4 * (4 * (pReg L z ^ 2 + pReg L z * pReg K z + pReg K z ^ 2) - L.g₂)) * hz1
  have hPhiAn : AnalyticAt ℂ Phi 0 := by
    have hgd : AnalyticAt ℂ (deriv g) 0 := hg.deriv
    have hAL : AnalyticAt ℂ (pReg L) 0 := analyticAt_pReg L hmem0L
    have hAK : AnalyticAt ℂ (pReg K) 0 := analyticAt_pReg K hmem0K
    have hDL : AnalyticAt ℂ (pRegDeriv L) 0 := analyticAt_pRegDeriv L hmem0L
    have hDK : AnalyticAt ℂ (pRegDeriv K) 0 := analyticAt_pRegDeriv K hmem0K
    simp only [hPhidef, hGdef, hCdef]
    fun_prop (disch := assumption)
  have hPhi0 : Phi 0 = 0 := by
    have h1 : Tendsto Phi (𝓝[≠] (0 : ℂ)) (𝓝 (Phi 0)) :=
      hPhiAn.continuousAt.continuousWithinAt.tendsto
    have h2 : Tendsto Phi (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hPhizero.mono fun z hz => hz.symm)
    exact tendsto_nhds_unique h1 h2
  have hval : (4 * ((m : ℂ) + 1) + 12) * g 0 = 0 := by
    have := hPhi0
    simp only [hPhidef, hGdef, hCdef] at this
    simp at this
    linear_combination -this
  have hne0 : (4 * ((m : ℂ) + 1) + 12) ≠ 0 := by
    have : (4 * ((m : ℂ) + 1) + 12) = ((4 * m + 16 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Nat.cast_ne_zero]
    omega
  exact hg0 ((mul_eq_zero.mp hval).resolve_left hne0)




/-! ### Globalization -/

private lemma isConnected_offBoth (L K : PeriodPair) :
    IsConnected (((L.lattice : Set ℂ) ∪ (K.lattice : Set ℂ))ᶜ) := by
  have hcL : (L.lattice : Set ℂ).Countable :=
    countable_of_Lindelof_of_discrete (X := L.lattice)
  have hcK : (K.lattice : Set ℂ).Countable :=
    countable_of_Lindelof_of_discrete (X := K.lattice)
  exact Set.Countable.isConnected_compl_of_one_lt_rank (E := ℂ) (by simp) (hcL.union hcK)

/-- Period lattices with the same Weierstrass invariants have the same `℘`-function away from
the two lattices. -/
theorem weierstrassP_eqOn_of_invariants_eq (L K : PeriodPair) (h₂ : L.g₂ = K.g₂)
    (h₃ : L.g₃ = K.g₃) :
    Set.EqOn ℘[L] ℘[K] (((L.lattice : Set ℂ) ∪ (K.lattice : Set ℂ))ᶜ) := by
  set V : Set ℂ := (((L.lattice : Set ℂ) ∪ (K.lattice : Set ℂ))ᶜ) with hV
  have hanalytic : AnalyticOnNhd ℂ (fun z => ℘[L] z - ℘[K] z) V := by
    intro z hz
    exact (L.analyticOnNhd_weierstrassP z fun h => hz (Or.inl h)).sub
      (K.analyticOnNhd_weierstrassP z fun h => hz (Or.inr h))
  -- a base point close to the origin
  have hN : {z : ℂ | pReg L z = pReg K z} ∩ (((L.lattice : Set ℂ) \ {0})ᶜ ∩
      ((K.lattice : Set ℂ) \ {0})ᶜ) ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (pReg_eventuallyEq L K h₂ h₃)
      (Filter.inter_mem (compl_lattice_diff_zero_mem_nhds L) (compl_lattice_diff_zero_mem_nhds K))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hN
  set p : ℂ := ((ε / 2 : ℝ) : ℂ) with hp
  have hpne : p ≠ 0 := by
    simp only [hp, ne_eq, Complex.ofReal_eq_zero]
    positivity
  have hpball : p ∈ Metric.ball (0 : ℂ) ε := by
    simp only [Metric.mem_ball, dist_zero_right, hp, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
  have hopen : IsOpen (Metric.ball (0 : ℂ) ε \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hloc : (fun z => ℘[L] z - ℘[K] z) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hopen.mem_nhds ⟨hpball, hpne⟩] with z hz
    have hz0 : z ≠ 0 := hz.2
    have hzN := hsub hz.1
    have h1 : pReg L z = pReg K z := hzN.1
    simp only [Pi.zero_apply]
    rw [weierstrassP_eq_pReg_add, weierstrassP_eq_pReg_add, h1]
    ring
  have hpV : p ∈ V := by
    have hzN := hsub hpball
    refine fun hmem => ?_
    rcases hmem with h | h
    · exact hzN.2.1 ⟨h, hpne⟩
    · exact hzN.2.2 ⟨h, hpne⟩
  have hglobal := hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_offBoth L K).isPreconnected hpV hloc
  intro z hz
  have := hglobal hz
  simpa [sub_eq_zero] using! this

private lemma lattice_subset_of_invariants_eq (L K : PeriodPair) (h₂ : L.g₂ = K.g₂)
    (h₃ : L.g₃ = K.g₃) : (L.lattice : Set ℂ) ⊆ (K.lattice : Set ℂ) := by
  intro l hl
  by_contra hlK
  have heq := weierstrassP_eqOn_of_invariants_eq L K h₂ h₃
  have hnear : ℘[L] =ᶠ[𝓝[≠] l] ℘[K] := by
    have h1 : ∀ᶠ z in 𝓝 l, z ∈ ((L.lattice : Set ℂ) \ {l})ᶜ :=
      L.compl_lattice_diff_singleton_mem_nhds l
    have h2 : ∀ᶠ z in 𝓝 l, z ∈ ((K.lattice : Set ℂ))ᶜ :=
      K.isClosed_lattice.isOpen_compl.mem_nhds hlK
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with z hz1 hz2 hz3
    have hzl : z ≠ l := hz3
    have hzL : z ∉ (L.lattice : Set ℂ) := fun h => hz1 ⟨h, hzl⟩
    exact heq (by simpa using! ⟨hzL, hz2⟩)
  have horder : meromorphicOrderAt ℘[L] l = meromorphicOrderAt ℘[K] l :=
    meromorphicOrderAt_congr hnear
  have hanalytic : AnalyticAt ℂ ℘[K] l := K.analyticOnNhd_weierstrassP l hlK
  have hnonneg : 0 ≤ meromorphicOrderAt ℘[K] l := hanalytic.meromorphicOrderAt_nonneg
  rw [L.order_weierstrassP l hl] at horder
  rw [← horder] at hnonneg
  exact absurd hnonneg (by decide)

/-- **Rigidity of the Weierstrass invariants.**  Two complex period lattices with the same
`g₂` and `g₃` are equal. -/
theorem lattice_eq_of_invariants_eq (L K : PeriodPair) (h₂ : L.g₂ = K.g₂)
    (h₃ : L.g₃ = K.g₃) : L.lattice = K.lattice := by
  apply SetLike.ext'
  exact Set.Subset.antisymm (lattice_subset_of_invariants_eq L K h₂ h₃)
    (lattice_subset_of_invariants_eq K L h₂.symm h₃.symm)

/-! ### Scaling a period pair -/

/-- The period pair obtained by scaling both periods by a nonzero complex number. -/
noncomputable def scalePair (s : ℂ) (hs : s ≠ 0) (L : PeriodPair) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hmul : s * (a • L.ω₁ + b • L.ω₂) = 0 := by
      rw [← hab]
      simp only [Complex.real_smul]
      ring
    have h2 : a • L.ω₁ + b • L.ω₂ = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hs
      · exact h
    exact LinearIndependent.pair_iff.mp L.indep a b h2

@[simp] lemma scalePair_ω₁ (s : ℂ) (hs : s ≠ 0) (L : PeriodPair) :
    (scalePair s hs L).ω₁ = s * L.ω₁ := rfl

@[simp] lemma scalePair_ω₂ (s : ℂ) (hs : s ≠ 0) (L : PeriodPair) :
    (scalePair s hs L).ω₂ = s * L.ω₂ := rfl

lemma mem_scalePair_iff (s : ℂ) (hs : s ≠ 0) (L : PeriodPair) (w : ℂ) :
    w ∈ L.lattice ↔ s * w ∈ (scalePair s hs L).lattice := by
  simp only [PeriodPair.mem_lattice, scalePair_ω₁, scalePair_ω₂]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, mul_left_cancel₀ hs ?_⟩
    rw [← h]
    ring

/-- A variable change between two short Weierstrass models is a pure scaling. -/
lemma variableChange_short (C : WeierstrassCurve.VariableChange ℂ) (a₄ a₆ b₄ b₆ : ℂ)
    (h : C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ) = ⟨0, 0, 0, b₄, b₆⟩) :
    b₄ = ((C.u⁻¹ : ℂˣ) : ℂ) ^ 4 * a₄ ∧ b₆ = ((C.u⁻¹ : ℂˣ) : ℂ) ^ 6 * a₆ := by
  have hu : ((C.u⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h1 : (C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)).a₁ = 0 := by rw [h]
  have h2 : (C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)).a₂ = 0 := by rw [h]
  have h3 : (C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)).a₃ = 0 := by rw [h]
  have h4 : (C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)).a₄ = b₄ := by rw [h]
  have h6 : (C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)).a₆ = b₆ := by rw [h]
  rw [WeierstrassCurve.variableChange_a₁] at h1
  rw [WeierstrassCurve.variableChange_a₂] at h2
  rw [WeierstrassCurve.variableChange_a₃] at h3
  rw [WeierstrassCurve.variableChange_a₄] at h4
  rw [WeierstrassCurve.variableChange_a₆] at h6
  simp only at h1 h2 h3 h4 h6
  have hu2 : ((C.u⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hu3 : ((C.u⁻¹ : ℂˣ) : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ hu
  have hs0 : C.s = 0 := by
    rcases mul_eq_zero.mp h1 with hx | hx
    · exact absurd hx hu
    · linear_combination hx / 2
  have hr0 : C.r = 0 := by
    rcases mul_eq_zero.mp h2 with hx | hx
    · exact absurd hx hu2
    · rw [hs0] at hx
      linear_combination hx / 3
  have ht0 : C.t = 0 := by
    rcases mul_eq_zero.mp h3 with hx | hx
    · exact absurd hx hu3
    · rw [hr0] at hx
      linear_combination hx / 2
  refine ⟨?_, ?_⟩
  · rw [← h4, hs0, hr0, ht0]
    ring
  · rw [← h6, hr0, ht0]
    ring

end PeriodLatticeRigidity
end VasiuICM
