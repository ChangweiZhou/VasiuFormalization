import RequestProject.Vasiu.PeriodStageCoordinates
import RequestProject.Vasiu.PeriodSeriesHolomorphic
import RequestProject.Vasiu.PeriodNormalFormExplicit

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# The normal-form coordinates of a period curve as holomorphic functions of the period

For integers `(a₀, b₀)`, `(a₁, b₁)` giving a level-three basis and `(a, b)` giving a further
division point, the normalised coordinates of the period curve `ℂ / (ℤ + ℤ z)` and of its
division points are explicit rational functions of `g₂(z)`, `℘` and `℘'` at the division points.
This file writes them down and proves they are holomorphic on `ℂ ∖ ℝ` wherever the two
denominators do not vanish.
-/
noncomputable section
open Complex
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open StandardModularHodgePeriod WeierstrassCurve PeriodSeries

theorem periodPair_eq_pair (J : HodgeDomain) :
    periodPair J = PeriodSeries.pair (period J) (period_im_ne_zero J) := rfl

theorem lin_div (z : ℂ) (N : ℕ) (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * z) / (N : ℂ) = lin z ((a : ℝ) / N) ((b : ℝ) / N) := by
  simp only [lin]
  push_cast
  ring

/-- Coordinates of a division point of a period curve. -/
theorem periodLevelPoint_coords (J : HodgeDomain) (N : ℕ) (a b : ℤ) {x y : ℂ}
    (h : (model J).toAffine.Nonsingular x y)
    (he : Affine.Point.some x y h = periodLevelPoint J N a b) :
    x = wp ((a : ℝ) / N) ((b : ℝ) / N) (period J) ∧
      y = wp' ((a : ℝ) / N) ((b : ℝ) / N) (period J) / 2 := by
  have hz := period_im_ne_zero J
  unfold periodLevelPoint uniformizationAddHom at he
  change Affine.Point.some x y h = (periodPair J).toPoint (periodPair_discriminantNeZero J) _ at he
  by_cases hw : ((a : ℂ) + (b : ℂ) * period J) / (N : ℂ) ∈ (periodPair J).lattice
  · rw [PeriodPair.toPoint_of_mem _ _ hw] at he
    exact absurd he (Affine.Point.some_ne_zero h)
  · rw [PeriodPair.toPoint_of_notMem _ _ hw, Affine.Point.some.injEq] at he
    rw [lin_div, periodPair_eq_pair] at he
    rw [← pair_weierstrassP (period J) hz, ← pair_derivWeierstrassP (period J) hz]
    exact he

/-! ## The explicit functions -/

section Explicit
variable (α₀ β₀ α₁ β₁ : ℝ)

/-- First level-three point. -/
def nx0 (z : ℂ) : ℂ := wp α₀ β₀ z
def ny0 (z : ℂ) : ℂ := wp' α₀ β₀ z / 2
/-- Tangent slope at the first point. -/
def nslope (z : ℂ) : ℂ := (3 * nx0 α₀ β₀ z ^ 2 - g₂ z / 4) / (2 * ny0 α₀ β₀ z)
def nx' (z : ℂ) : ℂ := wp α₁ β₁ z - nx0 α₀ β₀ z
def ny' (z : ℂ) : ℂ := wp' α₁ β₁ z / 2 - nslope α₀ β₀ z * nx' α₀ β₀ α₁ β₁ z - ny0 α₀ β₀ z
/-- The denominator of the scaling. -/
def nden (z : ℂ) : ℂ :=
  (2 * nslope α₀ β₀ z) ^ 2 * ny' α₀ β₀ α₁ β₁ z + 6 * nx' α₀ β₀ α₁ β₁ z * ny' α₀ β₀ α₁ β₁ z +
    3 * (2 * ny0 α₀ β₀ z) * nx' α₀ β₀ α₁ β₁ z
/-- The scaling `u⁻¹`. -/
def nv (z : ℂ) : ℂ :=
  (3 * nx' α₀ β₀ α₁ β₁ z ^ 2 - 2 * nslope α₀ β₀ z * ny' α₀ β₀ α₁ β₁ z) / nden α₀ β₀ α₁ β₁ z
/-- Normalised `x` of the division point with real coordinates `(α, β)`. -/
def nX (α β : ℝ) (z : ℂ) : ℂ := nv α₀ β₀ α₁ β₁ z ^ 2 * (wp α β z - nx0 α₀ β₀ z)
/-- Normalised `y` of the division point with real coordinates `(α, β)`. -/
def nY (α β : ℝ) (z : ℂ) : ℂ :=
  nv α₀ β₀ α₁ β₁ z ^ 3 * (wp' α β z / 2 - nslope α₀ β₀ z * (wp α β z - nx0 α₀ β₀ z) - ny0 α₀ β₀ z)

variable {α₀ β₀ α₁ β₁}

theorem differentiableOn_nX_nY (h0 : ¬ ∃ m n : ℤ, (m : ℝ) = α₀ ∧ (n : ℝ) = β₀)
    (h1 : ¬ ∃ m n : ℤ, (m : ℝ) = α₁ ∧ (n : ℝ) = β₁)
    (hy : ∀ z ∈ nonreal, ny0 α₀ β₀ z ≠ 0) (hd : ∀ z ∈ nonreal, nden α₀ β₀ α₁ β₁ z ≠ 0)
    {α β : ℝ} (h : ¬ ∃ m n : ℤ, (m : ℝ) = α ∧ (n : ℝ) = β) :
    DifferentiableOn ℂ (nX α₀ β₀ α₁ β₁ α β) nonreal ∧
      DifferentiableOn ℂ (nY α₀ β₀ α₁ β₁ α β) nonreal := by
  have dx0 : DifferentiableOn ℂ (nx0 α₀ β₀) nonreal := differentiableOn_wp h0
  have dy0 : DifferentiableOn ℂ (ny0 α₀ β₀) nonreal := (differentiableOn_wp' h0).div_const 2
  have ds : DifferentiableOn ℂ (nslope α₀ β₀) nonreal :=
    (((dx0.pow 2).const_mul 3).sub (differentiableOn_g₂.div_const 4)).div
      (dy0.const_mul 2) (fun z hz => mul_ne_zero two_ne_zero (hy z hz))
  have dx' : DifferentiableOn ℂ (nx' α₀ β₀ α₁ β₁) nonreal := (differentiableOn_wp h1).sub dx0
  have dy' : DifferentiableOn ℂ (ny' α₀ β₀ α₁ β₁) nonreal :=
    (((differentiableOn_wp' h1).div_const 2).sub (ds.mul dx')).sub dy0
  have dd : DifferentiableOn ℂ (nden α₀ β₀ α₁ β₁) nonreal :=
    ((((ds.const_mul 2).pow 2).mul dy').add ((dx'.const_mul 6).mul dy')).add
      ((dy0.const_mul 2).const_mul 3 |>.mul dx')
  have dv : DifferentiableOn ℂ (nv α₀ β₀ α₁ β₁) nonreal :=
    (((dx'.pow 2).const_mul 3).sub ((ds.const_mul 2).mul dy')).div dd hd
  have dxa : DifferentiableOn ℂ (fun z => wp α β z - nx0 α₀ β₀ z) nonreal :=
    (differentiableOn_wp h).sub dx0
  refine ⟨(dv.pow 2).mul dxa, (dv.pow 3).mul ?_⟩
  exact (((differentiableOn_wp' h).div_const 2).sub (ds.mul dxa)).sub dy0

end Explicit

local instance stageHolElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

/-- The slope of the period curve at a point with `y ≠ 0`. -/
theorem model_slope (J : HodgeDomain) {x y : ℂ} (hy : y ≠ 0) :
    (model J).toAffine.slope x x y y = (3 * x ^ 2 - (periodPair J).g₂ / 4) / (2 * y) := by
  have hn : y ≠ (model J).toAffine.negY x y := by
    simp only [Affine.negY, model]
    intro h
    apply hy
    linear_combination h / 2
  rw [Affine.slope_of_Y_ne rfl hn]
  simp only [Affine.negY, model]
  congr 1
  · ring
  · ring

/-- **The normalised coordinates of a period curve.** If a change of variables `V` normalises the
period curve of `J` with the level-three basis at the division points with integer coordinates
`(a₀, b₀)`, `(a₁, b₁)` over `3`, then it acts on every division point by the explicit functions of
the period, and the two denominators do not vanish there. -/
theorem normalizing_values (J : HodgeDomain) (a0 b0 a1 b1 : ℤ)
    (phi : StandardModularFineLevelThreeScheme.CoordinateRing →+* ℂ) (V : VariableChange ℂ)
    {x0 y0 x1 y1 : ℂ} (hP : (model J).toAffine.Nonsingular x0 y0)
    (hQ : (model J).toAffine.Nonsingular x1 y1)
    (hp : Affine.Point.some _ _ hP = periodLevelPoint J 3 a0 b0)
    (hq : Affine.Point.some _ _ hQ = periodLevelPoint J 3 a1 b1)
    (hPo : addOrderOf (Affine.Point.some _ _ hP) = 3) (hQo : addOrderOf (Affine.Point.some _ _ hQ) = 3)
    (hne : x1 ≠ x0)
    (hV : V • model J = StandardModularFineLevelThreeScheme.fibreCurve phi)
    (h0x : StandardModularFineLevelThreeScheme.variableChangeX V x0 = 0)
    (h0y : StandardModularFineLevelThreeScheme.variableChangeY V x0 y0 = 0)
    (h1x : StandardModularFineLevelThreeScheme.variableChangeX V x1 =
      phi StandardModularFineLevelThreeScheme.c)
    (h1y : StandardModularFineLevelThreeScheme.variableChangeY V x1 y1 =
      phi (StandardModularFineLevelThreeScheme.b + StandardModularFineLevelThreeScheme.c)) :
    let α₀ : ℝ := (a0 : ℝ) / 3
    let β₀ : ℝ := (b0 : ℝ) / 3
    let α₁ : ℝ := (a1 : ℝ) / 3
    let β₁ : ℝ := (b1 : ℝ) / 3
    ny0 α₀ β₀ (period J) ≠ 0 ∧ nden α₀ β₀ α₁ β₁ (period J) ≠ 0 ∧
    ∀ (N : ℕ) (a b : ℤ) (x y : ℂ) (h : (model J).toAffine.Nonsingular x y),
      Affine.Point.some x y h = periodLevelPoint J N a b →
      StandardModularFineLevelThreeScheme.variableChangeX V x =
          nX α₀ β₀ α₁ β₁ ((a : ℝ) / N) ((b : ℝ) / N) (period J) ∧
        StandardModularFineLevelThreeScheme.variableChangeY V x y =
          nY α₀ β₀ α₁ β₁ ((a : ℝ) / N) ((b : ℝ) / N) (period J) := by
  intro α₀ β₀ α₁ β₁
  classical
  have hd : (model J).Δ ≠ 0 := (periodPair_discriminantNeZero J).weierstrassCurveFLT_Δ_ne_zero
  obtain ⟨hx0, hy0⟩ := periodLevelPoint_coords J 3 a0 b0 hP hp
  obtain ⟨hx1, hy1⟩ := periodLevelPoint_coords J 3 a1 b1 hQ hq
  have hc3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [hc3] at hx0 hy0 hx1 hy1
  obtain ⟨hA3, hDD, beta, gamma, Ve, hadm, hVe, he0x, he0y, he1x, he1y, heX, heY⟩ :=
    StandardModularFineLevelThreeScheme.explicit_normalization hd hP hPo hQ hQo hne
  have hfib : StandardModularFineLevelThreeScheme.fibreCurve phi =
      StandardModularFineLevelThreeScheme.paramCurve (phi StandardModularFineLevelThreeScheme.b)
        (phi StandardModularFineLevelThreeScheme.c) := by
    ext <;> simp [StandardModularFineLevelThreeScheme.fibreCurve,
      StandardModularFineLevelThreeScheme.universalCurve,
      StandardModularFineLevelThreeScheme.paramCurve,
      StandardModularFineLevelThreeScheme.deuringCurve,
      StandardModularFineLevelThreeScheme.paramA3,
      StandardModularFineLevelThreeScheme.a1_formula,
      StandardModularFineLevelThreeScheme.a3_formula, map_ofNat]
  have hVeq : V = Ve :=
    StandardModularFineLevelThreeScheme.normalization_unique hadm hVe he0x he0y he1x he1y
      (hV.trans hfib) h0x h0y (by rw [h1x]) (by rw [h1y, map_add])
  subst hVeq
  have hy0ne : y0 ≠ 0 := by
    intro h; apply hA3; simp only [model]; rw [h]; ring
  have hsl := model_slope J (x := x0) hy0ne
  have hg : (periodPair J).g₂ = g₂ (period J) := by
    rw [periodPair_eq_pair]; exact pair_g₂ _ _
  rw [hg] at hsl
  have hs : (model J).toAffine.slope x0 x0 y0 y0 = nslope α₀ β₀ (period J) := by
    rw [hsl, hx0, hy0]; rfl
  have hny0 : ny0 α₀ β₀ (period J) = y0 := by rw [hy0]; rfl
  have hnx0 : nx0 α₀ β₀ (period J) = x0 := by rw [hx0]; rfl
  have hnx' : nx' α₀ β₀ α₁ β₁ (period J) = x1 - x0 := by
    simp only [nx']; rw [hnx0, hx1]
  have hny' : ny' α₀ β₀ α₁ β₁ (period J) = y1 - (model J).toAffine.slope x0 x0 y0 y0 * (x1 - x0) - y0 := by
    simp only [ny']; rw [hnx', hny0, hs, hy1]
  have ha1 : (model J).a₁ = 0 := rfl
  have ha3 : (model J).a₃ = 0 := rfl
  have hden : nden α₀ β₀ α₁ β₁ (period J) =
      ((model J).a₁ + 2 * (model J).toAffine.slope x0 x0 y0 y0) ^ 2 *
        (y1 - (model J).toAffine.slope x0 x0 y0 y0 * (x1 - x0) - y0) +
      6 * (x1 - x0) * (y1 - (model J).toAffine.slope x0 x0 y0 y0 * (x1 - x0) - y0) +
      3 * ((model J).a₃ + (model J).a₁ * x0 + 2 * y0) * (x1 - x0) := by
    simp only [nden]; rw [hny', hnx', hny0, hs, ha1, ha3]; ring
  have hv : nv α₀ β₀ α₁ β₁ (period J) =
      (3 * (x1 - x0) ^ 2 - ((model J).a₁ + 2 * (model J).toAffine.slope x0 x0 y0 y0) *
        (y1 - (model J).toAffine.slope x0 x0 y0 y0 * (x1 - x0) - y0)) /
      (((model J).a₁ + 2 * (model J).toAffine.slope x0 x0 y0 y0) ^ 2 *
        (y1 - (model J).toAffine.slope x0 x0 y0 y0 * (x1 - x0) - y0) +
      6 * (x1 - x0) * (y1 - (model J).toAffine.slope x0 x0 y0 y0 * (x1 - x0) - y0) +
      3 * ((model J).a₃ + (model J).a₁ * x0 + 2 * y0) * (x1 - x0)) := by
    simp only [nv]; rw [hden, hnx', hny', hs, ha1]; ring
  refine ⟨by rw [hny0]; exact hy0ne, by rw [hden]; exact hDD, ?_⟩
  intro N a b x y h hxy
  obtain ⟨hx, hy⟩ := periodLevelPoint_coords J N a b h hxy
  constructor
  · rw [heX x]; simp only [nX]; rw [hv, ← hx, hnx0]
  · rw [heY x y]; simp only [nY]; rw [hv, ← hx, ← hy, hnx0, hny0, hs]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.normalizing_values
#print axioms VasiuICM.StandardModularPeriodUniformization.differentiableOn_nX_nY
