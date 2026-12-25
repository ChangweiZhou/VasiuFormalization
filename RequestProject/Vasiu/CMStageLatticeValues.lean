import RequestProject.Vasiu.CMLatticeScaling
import RequestProject.Vasiu.CMDeuringNormalization
import RequestProject.Vasiu.PeriodStageValueExplicit

/-!
# The stage coordinates are Deuring coordinates of the lattice `φ_J(q ℤ²)`

`nX_period_eq` and `nY_period_eq`: at the period of `q⁻¹ J q`, the normalised coordinates of the
division point with rational coordinates `x` are the Deuring coordinates of the Weierstrass data
of `hodgePair J q` at the points `φ_J(q x)`.
-/
noncomputable section
namespace VasiuICM.CanonicalShimuraModel
open StandardModularPeriodUniformization PeriodSeries ModularCurveShimura
open StandardModularFullLevelReduction StandardModularHodgePeriod

/-- The Weierstrass data `(℘(φ_J(q x)), ℘'(φ_J(q x))/2)` of `hodgePair J q`. -/
def latX (J : HodgeDomain) (q : RationalMatrixGL2) (x : Fin 2 → ℚ) : ℂ :=
  (hodgePair J q).weierstrassP (hodgeVec J ((q : Matrix (Fin 2) (Fin 2) ℚ).mulVec x))
def latY (J : HodgeDomain) (q : RationalMatrixGL2) (x : Fin 2 → ℚ) : ℂ :=
  (hodgePair J q).derivWeierstrassP (hodgeVec J ((q : Matrix (Fin 2) (Fin 2) ℚ).mulVec x)) / 2

theorem wp_eq_latX (J : HodgeDomain) (q : RationalMatrixGL2) (x : Fin 2 → ℚ) :
    wp (x 0) (x 1) (period (conjPoint J q)) = (omegaUnit J q : ℂ) ^ 2 * latX J q x := by
  rw [latX, hodgePair_weierstrassP]
  field_simp

theorem wp'_eq_latY (J : HodgeDomain) (q : RationalMatrixGL2) (x : Fin 2 → ℚ) :
    wp' (x 0) (x 1) (period (conjPoint J q)) / 2 = (omegaUnit J q : ℂ) ^ 3 * latY J q x := by
  rw [latY, hodgePair_derivWeierstrassP]
  field_simp

theorem g₂_eq_lat (J : HodgeDomain) (q : RationalMatrixGL2) :
    g₂ (period (conjPoint J q)) = (omegaUnit J q : ℂ) ^ 4 * (hodgePair J q).g₂ := by
  rw [hodgePair_g₂]
  field_simp

theorem nX_period_eq (J : HodgeDomain) (q : RationalMatrixGL2) (x₀ x₁ x : Fin 2 → ℚ) :
    nX (x₀ 0) (x₀ 1) (x₁ 0) (x₁ 1) (x 0) (x 1) (period (conjPoint J q)) =
      deuringX (hodgePair J q).g₂ (latX J q x₀) (latY J q x₀) (latX J q x₁) (latY J q x₁)
        (latX J q x) := by
  rw [nX_eq_deuringX, wp_eq_latX, wp_eq_latX, wp_eq_latX, wp'_eq_latY, wp'_eq_latY, g₂_eq_lat,
    deuringX_scale _ (omegaUnit J q).ne_zero]

theorem nY_period_eq (J : HodgeDomain) (q : RationalMatrixGL2) (x₀ x₁ x : Fin 2 → ℚ) :
    nY (x₀ 0) (x₀ 1) (x₁ 0) (x₁ 1) (x 0) (x 1) (period (conjPoint J q)) =
      deuringY (hodgePair J q).g₂ (latX J q x₀) (latY J q x₀) (latX J q x₁) (latY J q x₁)
        (latX J q x) (latY J q x) := by
  rw [nY_eq_deuringY, wp_eq_latX, wp_eq_latX, wp_eq_latX, wp'_eq_latY, wp'_eq_latY, wp'_eq_latY,
    g₂_eq_lat, deuringY_scale _ (omegaUnit J q).ne_zero]

end VasiuICM.CanonicalShimuraModel
