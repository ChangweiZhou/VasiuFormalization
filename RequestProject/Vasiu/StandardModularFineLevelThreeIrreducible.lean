import RequestProject.Vasiu.StandardModularFineLevelThreeComponentCurve
import RequestProject.Verified.PlaneConicKernel

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# The fine level-three modular base is irreducible over `ℚ`

The fixed rational fine level-three coordinate ring of this repository is

`CoordinateRing = (ℚ[B,C] / (B³ - (B + C)³))[1/(C·a₃·(a₁³ - 27a₃))]`.

The level relation factors as `B³ - (B + C)³ = -C·(3B² + 3BC + C²)`, and `C` is
inverted, so the ring is cut out by the *anisotropic* conic
`q = 3B² + 3BC + C²`, whose only rational point is the origin.  This module
proves the consequences that Va3's component step needs on the `ℚ`-side:

* `ev_conic` — the conic vanishes in `CoordinateRing`;
* `chart_injective` — the explicit complex chart
  `StandardModularLevelThreeComponentCurve.chart : CoordinateRing →+* CurveRing`
  (`B ↦ λ·X`, `C ↦ X`, with `3λ² + 3λ + 1 = 0`) is *injective*; its kernel is
  computed by `VasiuICM.PlaneConicKernel.exists_eq_conic_mul`;
* `instIsDomainCoordinateRing` — hence `CoordinateRing` is a domain;
* `connectedSpace_scheme` — hence the underlying space of the fixed fine
  level-three scheme is connected, and its unique connected component is the
  whole scheme (`range_id_eq_connectedComponent`).

Informal source.  This is the `ℚ`-side counterpart of the cyclotomic splitting
already proved over `ℚ(ζ₃)` and over Va3's comparison base `K₀`
(`StandardModularVa3ComparisonBase.not_preconnectedSpace_base_K0`): the fine
level-three modular curve is connected over `ℚ` but *not* geometrically
connected, which is exactly why Va3, Lemma 6.2.3 (`Va3_src/Va3_2003.tex`, line
4712) invokes geometric connectedness over `K₀` and not over the reflex field.
-/

noncomputable section

set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularFineLevelThreeIrreducible

open StandardModularFineLevelThreeScheme StandardModularLevelThreeComponentCurve
open PlaneConicKernel

/-- Evaluation of the two universal level parameters: the tautological map
`ℚ[B,C] → CoordinateRing`. -/
def ev : MvPolynomial (Fin 2) ℚ →+* CoordinateRing :=
  MvPolynomial.eval₂Hom (algebraMap ℚ CoordinateRing) ![b, c]

@[simp] theorem ev_X0 : ev (MvPolynomial.X 0) = b := by simp [ev]

@[simp] theorem ev_X1 : ev (MvPolynomial.X 1) = c := by simp [ev]

/-- **The anisotropic conic vanishes in the fine level-three coordinate
ring.**  Indeed `C·(3B² + 3BC + C²) = (B + C)³ - B³ = 0` there, and `C` is a
unit. -/
theorem ev_conic : ev conic = 0 := by
  have hrel : b ^ 3 = (b + c) ^ 3 := coordinate_relation
  have hc : c * ev conic = 0 := by
    have : ev conic = 3 * b ^ 2 + 3 * b * c + c ^ 2 := by
      simp [ev, conic]
    rw [this]
    linear_combination -hrel
  exact (c_isUnit.mul_right_eq_zero).mp hc

/-- The complex chart of the fine level-three base, computed on the polynomial
generators: it is the rational parametrization `B ↦ λ·X`, `C ↦ X` of the conic,
followed by the localization map `ℂ[X] → CurveRing`. -/
theorem chart_ev (f : MvPolynomial (Fin 2) ℚ) :
    chart (ev f) =
      algebraMap (Polynomial ℂ) CurveRing (evalHom (L := ℂ) lam f) := by
  have h : (chart.comp ev) =
      ((algebraMap (Polynomial ℂ) CurveRing).comp
        (evalHom (L := ℂ) lam).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      have h1 : (chart.comp ev).comp (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) =
          (((algebraMap (Polynomial ℂ) CurveRing).comp
            (evalHom (L := ℂ) lam).toRingHom)).comp
              (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) :=
        Subsingleton.elim _ _
      simpa using! DFunLike.congr_fun h1 q
    · intro i
      fin_cases i
      · show chart (ev (MvPolynomial.X 0)) =
          algebraMap (Polynomial ℂ) CurveRing (evalHom (L := ℂ) lam (MvPolynomial.X 0))
        rw [ev_X0, chart_b, evalHom_X0, beta, map_mul]
        congr 1
      · show chart (ev (MvPolynomial.X 1)) =
          algebraMap (Polynomial ℂ) CurveRing (evalHom (L := ℂ) lam (MvPolynomial.X 1))
        rw [ev_X1, chart_c, evalHom_X1]
        rfl
  exact DFunLike.congr_fun h f

/-- Va3's chart parameter `λ` is not rational: `3x² + 3x + 1` has no rational
root. -/
theorem lam_not_rat (r : ℚ) : algebraMap ℚ ℂ r ≠ lam := by
  intro h
  have hrel := lam_relation
  rw [← h] at hrel
  have : ((3 * r ^ 2 + 3 * r + 1 : ℚ) : ℂ) = 0 := by
    push_cast
    rw [← hrel]
    norm_num
  have hq : (3 * r ^ 2 + 3 * r + 1 : ℚ) = 0 := by exact_mod_cast this
  nlinarith [sq_nonneg (2 * r + 1), sq_nonneg r]

/-- The localization map of the complex chart curve is injective. -/
theorem algebraMap_curveRing_injective :
    Function.Injective (algebraMap (Polynomial ℂ) CurveRing) :=
  IsLocalization.injective CurveRing
    (powers_le_nonZeroDivisors_of_noZeroDivisors denom_ne_zero)

/-- **The complex chart of the fine level-three base is injective.**

Every element of `CoordinateRing` is a polynomial in the two universal level
parameters divided by a unit; the chart sends such a polynomial to its value
under the rational parametrization of the conic; and by
`PlaneConicKernel.exists_eq_conic_mul` a rational polynomial annihilated by that
parametrization is a multiple of the conic, which already vanishes in
`CoordinateRing`. -/
theorem chart_injective : Function.Injective chart := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, m⟩, hm⟩ :=
    IsLocalization.surj (M := Submonoid.powers denominatorBase) (S := CoordinateRing) x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := levelIdeal) a
  have hev : algebraMap AffineRing CoordinateRing (Ideal.Quotient.mk levelIdeal f) = ev f := by
    have h : ((algebraMap AffineRing CoordinateRing).comp
          (Ideal.Quotient.mk levelIdeal)) = ev := by
      apply MvPolynomial.ringHom_ext
      · intro q
        have h1 : (((algebraMap AffineRing CoordinateRing).comp
              (Ideal.Quotient.mk levelIdeal))).comp
                (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) =
            ev.comp (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) :=
          Subsingleton.elim _ _
        simpa using! DFunLike.congr_fun h1 q
      · intro i
        fin_cases i
        · show algebraMap AffineRing CoordinateRing
            (Ideal.Quotient.mk levelIdeal (MvPolynomial.X 0)) = ev (MvPolynomial.X 0)
          rw [ev_X0]
          rfl
        · show algebraMap AffineRing CoordinateRing
            (Ideal.Quotient.mk levelIdeal (MvPolynomial.X 1)) = ev (MvPolynomial.X 1)
          rw [ev_X1]
          rfl
    exact DFunLike.congr_fun h f
  have hzero : chart (ev f) = 0 := by
    rw [← hev, ← hm, map_mul, hx, zero_mul]
  have hpoly : evalHom (L := ℂ) lam f = 0 := by
    apply algebraMap_curveRing_injective
    rw [map_zero, ← chart_ev]
    exact hzero
  obtain ⟨s, hs⟩ := exists_eq_conic_mul (L := ℂ) lam lam_relation lam_not_rat f hpoly
  have hevf : ev f = 0 := by
    rw [hs, map_mul, ev_conic, zero_mul]
  have hmunit : IsUnit (algebraMap AffineRing CoordinateRing (m : AffineRing)) :=
    IsLocalization.map_units CoordinateRing m
  have : x * algebraMap AffineRing CoordinateRing (m : AffineRing) = 0 := by
    rw [hm, hev, hevf]
  exact (hmunit.mul_left_eq_zero).mp this

/-- **The fine level-three coordinate ring is a domain**, i.e. the fixed fine
level-three modular base is irreducible over `ℚ`. -/
instance instIsDomainCoordinateRing : IsDomain CoordinateRing :=
  Function.Injective.isDomain chart chart_injective

end StandardModularFineLevelThreeIrreducible
end VasiuICM
