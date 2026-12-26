import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Integral

/-! # Bridge to TauCeti: torsion coordinates are algebraic (CM-4c of the plan for `CMMainTheorem`)

Let `Λ` be a lattice whose invariants `g₂, g₃` lie in a subfield `F ⊆ ℂ`. The Weierstrass curve
`y² = x³ - (g₂/4) x - g₃/4` of `Λ` is then the base change of a curve over `F`, and TauCeti's
division-polynomial argument (`WeierstrassCurve.isIntegral_x_of_zsmul_eq_zero`) shows that the
coordinates `(℘(z), ℘'(z)/2)` of a torsion point `z ∈ (1/N)Λ ∖ Λ` are integral over `F`.
-/

noncomputable section

namespace VasiuICM.TauCetiBridge

open WeierstrassCurve

/-- The Weierstrass curve of `Λ` as a curve over a subfield `F` containing `g₂, g₃`. -/
def latticeCurveOver (L : PeriodPair) (F : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ F)
    (h3 : L.g₃ ∈ F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := ⟨-(L.g₂ / 4), F.neg_mem (F.div_mem h2 (F.algebraMap_mem 4))⟩
  a₆ := ⟨-(L.g₃ / 4), F.neg_mem (F.div_mem h3 (F.algebraMap_mem 4))⟩

theorem latticeCurveOver_baseChange (L : PeriodPair) (F : IntermediateField ℚ ℂ)
    (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) :
    (latticeCurveOver L F h2 h3).baseChange ℂ = L.weierstrassCurve := by
  ext <;> simp [latticeCurveOver, WeierstrassCurve.baseChange, PeriodPair.weierstrassCurve_a₁,
    PeriodPair.weierstrassCurve_a₂, PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve]

instance latticeCurveOver_isElliptic (L : PeriodPair) (F : IntermediateField ℚ ℂ)
    (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) : (latticeCurveOver L F h2 h3).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr fun h => L.weierstrassCurve_Δ_ne_zero ?_⟩
  rw [← latticeCurveOver_baseChange L F h2 h3, WeierstrassCurve.baseChange, map_Δ, h, map_zero]

lemma isIntegral_x_of_torsion_of_baseChange_eq {F : Type*} [Field F] {W : WeierstrassCurve F}
    [W.IsElliptic] [Algebra F ℂ] {E : WeierstrassCurve ℂ} (hW : W.baseChange ℂ = E) {n : ℤ}
    (hn : n ≠ 0) {x y : ℂ} (hns : E.toAffine.Nonsingular x y)
    (h : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0) : IsIntegral F x := by
  subst hW
  exact W.isIntegral_x_of_zsmul_eq_zero hn hns h

/-- **CM-4c.** If `g₂, g₃ ∈ F` and `N z ∈ Λ`, `z ∉ Λ`, then `℘(z)` and `℘'(z)/2` are integral
over `F`. -/
theorem isIntegral_weierstrassP_of_torsion (L : PeriodPair) (F : IntermediateField ℚ ℂ)
    (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F) {N : ℕ} (hN : N ≠ 0) {z : ℂ}
    (hz : (N : ℂ) * z ∈ L.lattice) (hz' : z ∉ L.lattice) :
    IsIntegral F (L.weierstrassP z) ∧ IsIntegral F (L.derivWeierstrassP z / 2) := by
  have hns := L.nonsingular_weierstrassP hz'
  have htors : N • L.weierstrassPoint z = 0 := by
    rw [L.nsmul_weierstrassPoint_eq_zero_iff, nsmul_eq_mul]
    exact hz
  rw [L.weierstrassPoint_of_notMem hz'] at htors
  have hJac : (N : ℤ) • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0 := by
    have h' := congrArg (Jacobian.Point.toAffineAddEquiv L.weierstrassCurve).symm
      (show (N : ℤ) • (Affine.Point.some _ _ hns : L.weierstrassCurve.toAffine.Point) = 0 by
        rw [natCast_zsmul]
        exact htors)
    rw [map_zsmul, map_zero] at h'
    simpa using h'
  have hx : IsIntegral F (L.weierstrassP z) :=
    isIntegral_x_of_torsion_of_baseChange_eq (latticeCurveOver_baseChange L F h2 h3)
      (by exact_mod_cast hN) hns hJac
  refine ⟨hx, ?_⟩
  -- `y² = x³ - (g₂/4) x - g₃/4` with `x` integral, so `y` is integral.
  have heq := L.equation_weierstrassP hz'
  have hy2 : (L.derivWeierstrassP z / 2) ^ 2 =
      L.weierstrassP z ^ 3 - L.g₂ / 4 * L.weierstrassP z - L.g₃ / 4 := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
      PeriodPair.weierstrassCurve_a₆] at heq
    linear_combination heq
  have hg2 : IsIntegral F (L.g₂ / 4) :=
    isIntegral_algebraMap (x := (⟨L.g₂ / 4, F.div_mem h2 (F.algebraMap_mem 4)⟩ : F))
  have hg3 : IsIntegral F (L.g₃ / 4) :=
    isIntegral_algebraMap (x := (⟨L.g₃ / 4, F.div_mem h3 (F.algebraMap_mem 4)⟩ : F))
  have hrhs : IsIntegral F ((L.derivWeierstrassP z / 2) ^ 2) := by
    rw [hy2]
    exact ((hx.pow 3).sub (hg2.mul hx)).sub hg3
  exact IsIntegral.of_pow (by norm_num : 0 < 2) hrhs

end VasiuICM.TauCetiBridge
