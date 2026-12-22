import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.MDifferentiable
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues

/-!
# The period lattice `⟨1, τ⟩` and its Eisenstein invariants

For `τ` in the upper half plane, `tauPair τ` is the Mathlib `PeriodPair` with periods
`1` and `τ`, so that its lattice is `ℤ + ℤ τ`.  This file identifies the lattice
Eisenstein series `G k` of `tauPair τ` with the classical Eisenstein series summed over
all pairs of integers, and derives the two analytic facts about the resulting functions
of `τ` that the complex uniformization argument needs:

* `tauPair_G` — `G k (⟨1, τ⟩) = ∑' v : Fin 2 → ℤ, (v₀ τ + v₁)⁻ᵏ`, Mathlib's `eisSummand`;
* `tendsto_tauPair_G` — the value at the cusp: `G k → 2 ζ(k)` as `Im τ → ∞`
  (`k` even, `k ≥ 3`), proved from Mathlib's `q`-expansion of the Eisenstein series
  together with an explicit bound on the divisor-sum `q`-series;
* `tendsto_tauPair_g₂`, `tendsto_tauPair_g₃`, `tendsto_tauPair_delta` — hence
  `g₂ → 4π⁴/3`, `g₃ → 8π⁶/27` and the discriminant `g₂³ - 27 g₃² → 0` at the cusp,
  while `g₂³` tends to the nonzero limit `64 π¹²/27`;
* `differentiableOn_tauPair_G` — holomorphy of `τ ↦ G k (⟨1, τ⟩)` on the upper half
  plane, obtained from Mathlib's holomorphy of level-one Eisenstein series.

No `sorry`, no new axiom.
-/

namespace VasiuICM
namespace EisensteinTauLattice

open Complex EisensteinSeries Filter Topology
open UpperHalfPlane hiding I

noncomputable section

/-! ### The period pair `⟨1, τ⟩` -/

/-- The period pair with periods `1` and `τ`, for `τ` in the upper half plane. -/
def tauPair (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := (τ : ℂ)
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [Complex.real_smul] at him hre
    have ht : t = 0 := him.resolve_right (ne_of_gt τ.im_pos)
    exact ⟨by simpa [ht] using! hre, ht⟩

@[simp] theorem tauPair_ω₁ (τ : ℍ) : (tauPair τ).ω₁ = 1 := rfl

@[simp] theorem tauPair_ω₂ (τ : ℍ) : (tauPair τ).ω₂ = (τ : ℂ) := rfl

/-- Integer pairs index the lattice of `tauPair τ`. -/
def latEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ (tauPair τ).lattice :=
  ((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans
    (tauPair τ).latticeEquivProd.symm.toEquiv

theorem latEquiv_coe (τ : ℍ) (v : Fin 2 → ℤ) :
    ((latEquiv τ v : (tauPair τ).lattice) : ℂ) = (v 0) * (τ : ℂ) + (v 1) := by
  simp [latEquiv, PeriodPair.latticeEquiv_symm_apply, tauPair]
  ring

/-- The lattice Eisenstein series of `⟨1, τ⟩` is the classical Eisenstein series
summed over all integer pairs. -/
theorem tauPair_G (k : ℕ) (τ : ℍ) :
    (tauPair τ).G k = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
  rw [PeriodPair.G, ← (latEquiv τ).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [eisSummand, latEquiv_coe, zpow_neg, zpow_natCast]

/-! ### The divisor-sum `q`-series tends to zero at the cusp -/

/-- The `q`-parameter. -/
abbrev qParam (τ : ℍ) : ℂ := cexp (2 * (Real.pi : ℂ) * Complex.I * τ)

theorem norm_qParam (τ : ℍ) : ‖qParam τ‖ = Real.exp (-(2 * Real.pi * τ.im)) := by
  rw [qParam, Complex.norm_exp]; congr 1; simp

theorem tendsto_norm_qParam : Tendsto (fun τ : ℍ => ‖qParam τ‖) atImInfty (𝓝 0) := by
  simp only [norm_qParam]
  have h1 : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := by
    rw [UpperHalfPlane.atImInfty]; exact tendsto_comap
  have h2 : Tendsto (fun y : ℝ => 2 * Real.pi * y) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  exact Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp h2).comp h1)

private theorem summable_base (m : ℕ) :
    Summable (fun n : ℕ+ => ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n : ℕ))) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n)) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    rw [Real.norm_eq_abs]; norm_num
  exact h.comp_injective PNat.coe_injective

/-- The divisor sum `σ_m n` is at most `n ^ (m + 1)`. -/
theorem sigma_le (m n : ℕ) : ((ArithmeticFunction.sigma m n : ℕ) : ℝ) ≤ (n : ℝ) ^ (m + 1) := by
  rw [ArithmeticFunction.sigma_apply]
  push_cast
  calc (∑ d ∈ n.divisors, (d : ℝ) ^ m) ≤ ∑ _d ∈ n.divisors, (n : ℝ) ^ m := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.divisor_le hd) m
    _ = n.divisors.card * (n : ℝ) ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (n : ℝ) ^ m := by
        have h1 : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.card_divisors_le_self n
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (n : ℝ) ^ (m + 1) := by ring

/-- The divisor-sum `q`-series is bounded by a constant multiple of `‖q‖`. -/
theorem norm_sigma_qseries_le (m : ℕ) (τ : ℍ) (ht : ‖qParam τ‖ ≤ 1 / 2) :
    ‖∑' n : ℕ+, ((ArithmeticFunction.sigma m n : ℕ) : ℂ) * (qParam τ) ^ (n : ℕ)‖
      ≤ (2 * ∑' n : ℕ+, ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n : ℕ))) * ‖qParam τ‖ := by
  set t := ‖qParam τ‖ with hts
  have ht0 : 0 ≤ t := norm_nonneg _
  have hbound : ∀ n : ℕ+, ‖((ArithmeticFunction.sigma m n : ℕ) : ℂ) * (qParam τ) ^ (n : ℕ)‖
      ≤ (2 * t) * ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n : ℕ)) := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : t ^ (n : ℕ) ≤ 2 * t * (1 / 2 : ℝ) ^ (n : ℕ) := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (n : ℕ) = k + 1 := ⟨(n : ℕ) - 1, by have h := n.pos; omega⟩
      rw [hk, pow_succ, pow_succ]
      have hkk : t ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ ht0 ht k
      nlinarith [pow_nonneg ht0 k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    calc ((ArithmeticFunction.sigma m n : ℕ) : ℝ) * t ^ (n : ℕ)
        ≤ ((n : ℕ) : ℝ) ^ (m + 1) * (2 * t * (1 / 2 : ℝ) ^ (n : ℕ)) :=
          mul_le_mul (sigma_le m n) h1 (by positivity) (by positivity)
      _ = (2 * t) * ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n : ℕ)) := by ring
  have hsummable : Summable (fun n : ℕ+ => (2 * t) * ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n : ℕ))) :=
    (summable_base m).mul_left _
  have hnorm : Summable
      (fun n : ℕ+ => ‖((ArithmeticFunction.sigma m n : ℕ) : ℂ) * (qParam τ) ^ (n : ℕ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsummable
  calc ‖∑' n : ℕ+, ((ArithmeticFunction.sigma m n : ℕ) : ℂ) * (qParam τ) ^ (n : ℕ)‖
      ≤ ∑' n : ℕ+, ‖((ArithmeticFunction.sigma m n : ℕ) : ℂ) * (qParam τ) ^ (n : ℕ)‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ+, (2 * t) * ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n : ℕ)) :=
        hnorm.tsum_le_tsum hbound hsummable
    _ = (2 * ∑' n : ℕ+, ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n : ℕ))) * t := by
        rw [tsum_mul_left]; ring

/-- The divisor-sum `q`-series vanishes at the cusp. -/
theorem tendsto_sigma_qseries (m : ℕ) :
    Tendsto (fun τ : ℍ => ∑' n : ℕ+, ((ArithmeticFunction.sigma m n : ℕ) : ℂ) *
      (qParam τ) ^ (n : ℕ)) atImInfty (𝓝 0) := by
  set C : ℝ := 2 * ∑' n : ℕ+, ((n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n : ℕ)) with hC
  refine squeeze_zero_norm' (a := fun τ : ℍ => C * ‖qParam τ‖) ?_ ?_
  · have h : ∀ᶠ τ : ℍ in atImInfty, ‖qParam τ‖ ≤ 1 / 2 :=
      tendsto_norm_qParam.eventually_le_const (by norm_num : (0:ℝ) < 1/2)
    filter_upwards [h] with τ hτ using norm_sigma_qseries_le m τ hτ
  · simpa using! tendsto_norm_qParam.const_mul C

/-! ### The value of the lattice Eisenstein series at the cusp -/

/-- At the cusp the lattice Eisenstein series of `⟨1, τ⟩` tends to `2 ζ(k)`. -/
theorem tendsto_tauPair_G {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    Tendsto (fun τ : ℍ => (tauPair τ).G k) atImInfty (𝓝 (2 * riemannZeta k)) := by
  have hEq : ∀ τ : ℍ, (tauPair τ).G k = 2 * riemannZeta k +
      2 * ((-2 * (Real.pi : ℂ) * Complex.I) ^ k / ((k - 1).factorial : ℂ)) *
        ∑' n : ℕ+, ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℂ) * (qParam τ) ^ (n : ℕ) := by
    intro τ
    rw [tauPair_G]
    exact tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow hk hk2 τ
  simp only [hEq]
  have h := (tendsto_sigma_qseries (k - 1)).const_mul
    (2 * ((-2 * (Real.pi : ℂ) * Complex.I) ^ k / ((k - 1).factorial : ℂ)))
  simpa using! tendsto_const_nhds.add h

/-! ### The invariants `g₂`, `g₃` and the discriminant at the cusp -/

theorem zeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have hb6 : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
    have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, h5, bernoulli'_three, Nat.choose]
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [hb6] at h ⊢
  rw [h]
  ring

theorem tendsto_tauPair_g₂ :
    Tendsto (fun τ : ℍ => (tauPair τ).g₂) atImInfty (𝓝 (4 * (Real.pi : ℂ) ^ 4 / 3)) := by
  have h := (tendsto_tauPair_G (k := 4) (by norm_num) (by decide)).const_mul (60 : ℂ)
  rw [show ((4 : ℕ) : ℂ) = (4 : ℂ) by norm_num, riemannZeta_four,
    show (60 : ℂ) * (2 * ((Real.pi : ℂ) ^ 4 / 90)) = 4 * (Real.pi : ℂ) ^ 4 / 3 by ring] at h
  simpa [PeriodPair.g₂] using! h

theorem tendsto_tauPair_g₃ :
    Tendsto (fun τ : ℍ => (tauPair τ).g₃) atImInfty (𝓝 (8 * (Real.pi : ℂ) ^ 6 / 27)) := by
  have h := (tendsto_tauPair_G (k := 6) (by norm_num) (by decide)).const_mul (140 : ℂ)
  rw [show ((6 : ℕ) : ℂ) = (6 : ℂ) by norm_num, zeta_six,
    show (140 : ℂ) * (2 * ((Real.pi : ℂ) ^ 6 / 945)) = 8 * (Real.pi : ℂ) ^ 6 / 27 by ring] at h
  simpa [PeriodPair.g₃] using! h

/-- The lattice discriminant vanishes at the cusp. -/
theorem tendsto_tauPair_delta :
    Tendsto (fun τ : ℍ => (tauPair τ).g₂ ^ 3 - 27 * (tauPair τ).g₃ ^ 2) atImInfty (𝓝 0) := by
  have h := (tendsto_tauPair_g₂.pow 3).sub ((tendsto_tauPair_g₃.pow 2).const_mul (27 : ℂ))
  have hval : (4 * (Real.pi : ℂ) ^ 4 / 3) ^ 3 - 27 * (8 * (Real.pi : ℂ) ^ 6 / 27) ^ 2 = 0 := by
    ring
  rw [hval] at h
  exact h

/-- The limit of `g₂ ^ 3` at the cusp is nonzero. -/
theorem tendsto_tauPair_g₂_cube :
    Tendsto (fun τ : ℍ => (tauPair τ).g₂ ^ 3) atImInfty
      (𝓝 (64 * (Real.pi : ℂ) ^ 12 / 27)) := by
  have h := tendsto_tauPair_g₂.pow 3
  have hval : (4 * (Real.pi : ℂ) ^ 4 / 3) ^ 3 = 64 * (Real.pi : ℂ) ^ 12 / 27 := by ring
  rw [hval] at h
  exact h

theorem cusp_g₂_cube_ne_zero : (64 * (Real.pi : ℂ) ^ 12 / 27) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp [hpi]

/-! ### Holomorphy in `τ` -/

/-- `τ ↦ G k (⟨1, τ⟩)`, transported to a function on the upper half plane as a subset
of `ℂ`, is holomorphic. -/
theorem differentiableOn_tauPair_G {k : ℕ} (hk : 3 ≤ k) :
    DifferentiableOn ℂ ((fun τ : ℍ => (tauPair τ).G k) ∘ ofComplex) upperHalfPlaneSet := by
  have hE : DifferentiableOn ℂ
      ((fun τ : ℍ => eisensteinSeries (N := 1) 0 (k : ℤ) τ) ∘ ofComplex) upperHalfPlaneSet := by
    have h := EisensteinSeries.eisensteinSeriesSIF_mdifferentiable (k := (k : ℤ)) (N := 1)
      (by exact_mod_cast hk) 0
    rw [UpperHalfPlane.mdifferentiable_iff] at h
    exact h
  have hEq : ∀ τ : ℍ, (tauPair τ).G k = riemannZeta k * eisensteinSeries (N := 1) 0 (k : ℤ) τ := by
    intro τ
    rw [tauPair_G]
    exact tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
  have : ((fun τ : ℍ => (tauPair τ).G k) ∘ ofComplex)
      = fun z : ℂ => riemannZeta k *
        ((fun τ : ℍ => eisensteinSeries (N := 1) 0 (k : ℤ) τ) ∘ ofComplex) z := by
    funext z
    simpa using! hEq (ofComplex z)
  rw [this]
  exact hE.const_mul _

end

end EisensteinTauLattice
end VasiuICM
