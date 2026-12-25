import RequestProject.Vasiu.PeriodStageHolomorphic

/-!
# The Deuring normalisation as a rational function of Weierstrass data

`deuringX` and `deuringY` are the coordinates, after the normalising change of variables, of a
point `(x, y)` of `y² = x³ - (g₂/4) x - g₃/4` with respect to two marked points `(x₀, y₀)`,
`(x₁, y₁)`. They are rational functions over `ℚ`, so commute with every ring endomorphism of `ℂ`
(`map_deuringX`), and they are invariant under `(g₂, x, y) ↦ (c⁴ g₂, c² x, c³ y)`
(`deuringX_scale`). The functions `nX`, `nY` of the period coordinate are their values at the
period-coordinate Weierstrass data (`nX_eq_deuringX`).
-/
noncomputable section
namespace VasiuICM.CanonicalShimuraModel
open StandardModularPeriodUniformization PeriodSeries

variable {F : Type*} [Field F]

def deuringSlope (g₂ x₀ y₀ : F) : F := (3 * x₀ ^ 2 - g₂ / 4) / (2 * y₀)
def deuringDen (g₂ x₀ y₀ x₁ y₁ : F) : F :=
  (2 * deuringSlope g₂ x₀ y₀) ^ 2 * (y₁ - deuringSlope g₂ x₀ y₀ * (x₁ - x₀) - y₀) +
    6 * (x₁ - x₀) * (y₁ - deuringSlope g₂ x₀ y₀ * (x₁ - x₀) - y₀) + 3 * (2 * y₀) * (x₁ - x₀)
def deuringV (g₂ x₀ y₀ x₁ y₁ : F) : F :=
  (3 * (x₁ - x₀) ^ 2 - 2 * deuringSlope g₂ x₀ y₀ * (y₁ - deuringSlope g₂ x₀ y₀ * (x₁ - x₀) - y₀)) /
    deuringDen g₂ x₀ y₀ x₁ y₁
def deuringX (g₂ x₀ y₀ x₁ y₁ x : F) : F := deuringV g₂ x₀ y₀ x₁ y₁ ^ 2 * (x - x₀)
def deuringY (g₂ x₀ y₀ x₁ y₁ x y : F) : F :=
  deuringV g₂ x₀ y₀ x₁ y₁ ^ 3 * (y - deuringSlope g₂ x₀ y₀ * (x - x₀) - y₀)

section Map
variable {F' : Type*} [Field F'] (σ : F →+* F')

theorem map_deuringSlope (g₂ x₀ y₀ : F) :
    σ (deuringSlope g₂ x₀ y₀) = deuringSlope (σ g₂) (σ x₀) (σ y₀) := by
  simp [deuringSlope, map_div₀, map_ofNat]

theorem map_deuringDen (g₂ x₀ y₀ x₁ y₁ : F) :
    σ (deuringDen g₂ x₀ y₀ x₁ y₁) = deuringDen (σ g₂) (σ x₀) (σ y₀) (σ x₁) (σ y₁) := by
  simp [deuringDen, map_deuringSlope, map_ofNat]

theorem map_deuringV (g₂ x₀ y₀ x₁ y₁ : F) :
    σ (deuringV g₂ x₀ y₀ x₁ y₁) = deuringV (σ g₂) (σ x₀) (σ y₀) (σ x₁) (σ y₁) := by
  simp [deuringV, map_div₀, map_deuringSlope, map_deuringDen, map_ofNat]

theorem map_deuringX (g₂ x₀ y₀ x₁ y₁ x : F) :
    σ (deuringX g₂ x₀ y₀ x₁ y₁ x) = deuringX (σ g₂) (σ x₀) (σ y₀) (σ x₁) (σ y₁) (σ x) := by
  simp [deuringX, map_deuringV]

theorem map_deuringY (g₂ x₀ y₀ x₁ y₁ x y : F) :
    σ (deuringY g₂ x₀ y₀ x₁ y₁ x y) =
      deuringY (σ g₂) (σ x₀) (σ y₀) (σ x₁) (σ y₁) (σ x) (σ y) := by
  simp [deuringY, map_deuringV, map_deuringSlope]

end Map

section Scale
variable (c : F) (hc : c ≠ 0)
include hc

theorem deuringSlope_scale (g₂ x₀ y₀ : F) :
    deuringSlope (c ^ 4 * g₂) (c ^ 2 * x₀) (c ^ 3 * y₀) = c * deuringSlope g₂ x₀ y₀ := by
  unfold deuringSlope
  rw [show 3 * (c ^ 2 * x₀) ^ 2 - c ^ 4 * g₂ / 4 = c ^ 4 * (3 * x₀ ^ 2 - g₂ / 4) by ring,
    show 2 * (c ^ 3 * y₀) = c ^ 3 * (2 * y₀) by ring, mul_div_mul_comm,
    show c ^ 4 / c ^ 3 = c by field_simp]

theorem deuringDen_scale (g₂ x₀ y₀ x₁ y₁ : F) :
    deuringDen (c ^ 4 * g₂) (c ^ 2 * x₀) (c ^ 3 * y₀) (c ^ 2 * x₁) (c ^ 3 * y₁) =
      c ^ 5 * deuringDen g₂ x₀ y₀ x₁ y₁ := by
  unfold deuringDen; rw [deuringSlope_scale c hc]; ring

theorem deuringV_scale (g₂ x₀ y₀ x₁ y₁ : F) :
    deuringV (c ^ 4 * g₂) (c ^ 2 * x₀) (c ^ 3 * y₀) (c ^ 2 * x₁) (c ^ 3 * y₁) =
      c⁻¹ * deuringV g₂ x₀ y₀ x₁ y₁ := by
  unfold deuringV
  rw [deuringDen_scale c hc, deuringSlope_scale c hc]
  rw [show 3 * (c ^ 2 * x₁ - c ^ 2 * x₀) ^ 2 - 2 * (c * deuringSlope g₂ x₀ y₀) *
      (c ^ 3 * y₁ - c * deuringSlope g₂ x₀ y₀ * (c ^ 2 * x₁ - c ^ 2 * x₀) - c ^ 3 * y₀) =
      c ^ 4 * (3 * (x₁ - x₀) ^ 2 - 2 * deuringSlope g₂ x₀ y₀ *
        (y₁ - deuringSlope g₂ x₀ y₀ * (x₁ - x₀) - y₀)) by ring, mul_div_mul_comm,
    show c ^ 4 / c ^ 5 = c⁻¹ by field_simp]

theorem deuringX_scale (g₂ x₀ y₀ x₁ y₁ x : F) :
    deuringX (c ^ 4 * g₂) (c ^ 2 * x₀) (c ^ 3 * y₀) (c ^ 2 * x₁) (c ^ 3 * y₁) (c ^ 2 * x) =
      deuringX g₂ x₀ y₀ x₁ y₁ x := by
  unfold deuringX; rw [deuringV_scale c hc]; field_simp

theorem deuringY_scale (g₂ x₀ y₀ x₁ y₁ x y : F) :
    deuringY (c ^ 4 * g₂) (c ^ 2 * x₀) (c ^ 3 * y₀) (c ^ 2 * x₁) (c ^ 3 * y₁) (c ^ 2 * x)
        (c ^ 3 * y) = deuringY g₂ x₀ y₀ x₁ y₁ x y := by
  unfold deuringY; rw [deuringV_scale c hc, deuringSlope_scale c hc]; field_simp

end Scale

theorem nX_eq_deuringX (α₀ β₀ α₁ β₁ α β : ℝ) (z : ℂ) :
    nX α₀ β₀ α₁ β₁ α β z = deuringX (g₂ z) (wp α₀ β₀ z) (wp' α₀ β₀ z / 2) (wp α₁ β₁ z)
      (wp' α₁ β₁ z / 2) (wp α β z) := rfl

theorem nY_eq_deuringY (α₀ β₀ α₁ β₁ α β : ℝ) (z : ℂ) :
    nY α₀ β₀ α₁ β₁ α β z = deuringY (g₂ z) (wp α₀ β₀ z) (wp' α₀ β₀ z / 2) (wp α₁ β₁ z)
      (wp' α₁ β₁ z / 2) (wp α β z) (wp' α β z / 2) := rfl

end VasiuICM.CanonicalShimuraModel
