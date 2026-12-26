import RequestProject.Vasiu.StandardModularResidualPeriodMarking
import RequestProject.Vasiu.StandardModularPeriodJInvariant

/-!
# Marked period uniformization under integral changes of basis

The lattice-sum reindexing argument adapts the standalone FLT source
`P2M/Sol/S_PeriodPair_weierstrassP_scale.lean` at commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef` (Apache-2.0; see
`third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`).
Here it applies to the exact lattice homothety, rather than requiring equality
of ordered period pairs, and also proves the derivative scaling formula.

Together with the existing coefficient weight formulas, this identifies the
curve and every affine three-torsion point under the same variable change.
Classifier invariance and principal-level adelic descent remain separate.
-/

namespace VasiuICM.StandardModularPeriodUniformization
open StandardModularPeriodJInvariant StandardModularFineLevelThreeScheme
open WeierstrassCurve
noncomputable section

/-- Reindex the two defining lattice sums under an actual homothety. -/
theorem weierstrass_coordinates_of_homothety {L K : PeriodPair} {s : ℂ}
    (hs : s ≠ 0) (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (s*z) = s⁻¹^2 * K.weierstrassP z ∧
    L.derivWeierstrassP (s*z) = s⁻¹^3 * K.derivWeierstrassP z := by
  let e : K.lattice ≃ L.lattice :=
    { toFun := fun w => ⟨s * w, (hmem w).mp w.2⟩
      invFun := fun w => ⟨s⁻¹ * w, (hmem _).mpr (by
        rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
        exact w.2)⟩
      left_inv := fun w => Subtype.ext (by simp [hs])
      right_inv := fun w => Subtype.ext (by simp [hs]) }
  constructor
  · unfold PeriodPair.weierstrassP
    rw [← e.tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro w
    change 1 / (s*z-s*(w:ℂ))^2 - 1 / (s*(w:ℂ))^2 = _
    rw [← mul_sub, mul_pow, mul_pow]
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  · unfold PeriodPair.derivWeierstrassP
    rw [← e.tsum_eq, mul_neg, ← tsum_mul_left]
    refine congrArg (fun t => -t) ?_
    apply tsum_congr
    intro w
    change 2 / (s*z-s*(w:ℂ))^3 = _
    rw [← mul_sub, mul_pow]
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring

theorem curve_and_coordinates_of_homothety {L K : PeriodPair} {s : ℂ}
    (hs : s ≠ 0) (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s*w ∈ L.lattice) :
    let V : VariableChange ℂ := ⟨Units.mk0 s hs,0,0,0⟩
    V • K.weierstrassCurveFLT = L.weierstrassCurveFLT ∧
      ∀ z : ℂ,
        variableChangeX V (K.weierstrassP z) = L.weierstrassP (s*z) ∧
        variableChangeY V (K.weierstrassP z) (K.derivWeierstrassP z / 2) =
          L.derivWeierstrassP (s*z) / 2 := by
  dsimp only
  constructor
  · have h₂ := g₂_of_homothety hs hmem
    have h₃ := g₃_of_homothety hs hmem
    ext <;> simp only [PeriodPair.weierstrassCurveFLT,
      WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val,
      Units.val_mk0, h₂, h₃] <;> ring
  · intro z
    obtain ⟨hx,hy⟩ := weierstrass_coordinates_of_homothety hs hmem z
    constructor
    · simpa [variableChangeX] using! hx.symm
    · simp only [variableChangeY, Units.val_inv_eq_inv_val, Units.val_mk0,
        zero_mul, sub_zero, hy]
      ring

theorem affine_toPoint_of_homothety {L K : PeriodPair} {s : ℂ}
    (hs : s ≠ 0) (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s*w ∈ L.lattice)
    (hK : K.DiscriminantNeZero) (hL : L.DiscriminantNeZero)
    {z x y : ℂ} (hP : K.weierstrassCurveFLT.toAffine.Nonsingular x y)
    (hp : Affine.Point.some _ _ hP = K.toPoint hK z) :
    let V : VariableChange ℂ := ⟨Units.mk0 s hs,0,0,0⟩
    ∃ hQ : L.weierstrassCurveFLT.toAffine.Nonsingular (variableChangeX V x)
        (variableChangeY V x y),
      Affine.Point.some _ _ hQ = L.toPoint hL (s*z) := by
  have hz : z ∉ K.lattice := by
    intro hz
    rw [K.toPoint_of_mem hK hz] at hp
    exact Affine.Point.some_ne_zero hP hp
  have hsz : s*z ∉ L.lattice := fun h => hz ((hmem z).mpr h)
  rw [K.toPoint_of_notMem hK hz] at hp
  cases hp
  obtain ⟨hx,hy⟩ := (curve_and_coordinates_of_homothety hs hmem).2 z
  dsimp only
  rw [hx, hy]
  exact ⟨(Affine.equation_iff_nonsingular_of_Δ_ne_zero
    hL.weierstrassCurveFLT_Δ_ne_zero).mp (L.equation_weierstrassP_FLT hsz),
    (L.toPoint_of_notMem hL hsz).symm⟩

open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer

/-- One actual variable change carries the curve and every affine torsion
point under the integral Hodge action, with the exact adjugate coefficients. -/
theorem exists_integralPeriodVariableChange (z : IntegralMatrixGL2) (J : HodgeDomain) :
    let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
    ∃ V : VariableChange ℂ, V • model K = model J ∧
      ∀ (m n : ℤ) (x y : ℂ) (hP : (model K).toAffine.Nonsingular x y),
        Affine.Point.some _ _ hP = thirdPeriodPoint K m n →
        ∃ hQ : (model J).toAffine.Nonsingular (variableChangeX V x) (variableChangeY V x y),
          Affine.Point.some _ _ hQ =
            thirdPeriodPoint J (z 1 1*m-z 0 1*n) (z 0 0*n-z 1 0*m) := by
  let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
  let s : ℂ := (z 1 1 : ℂ) - (z 1 0 : ℂ) * period J
  have hperiod := period_rational_conjugation (integralMatrixPoint z) J
  have hmatrix := rationalToRealGL2_integralMatrixPoint z
  have hperiod' : period K = ((z 0 0 : ℂ)*period J - (z 0 1 : ℂ)) / s := by
    simpa [K, s, hmatrix, integralMatrixToReals] using! hperiod
  have hs : s ≠ 0 := by
    intro h
    have hz : period K = 0 := by rw [hperiod', h]; simp
    exact period_im_ne_zero K (by simp [hz])
  have hmem : ∀ w : ℂ, w ∈ (periodPair K).lattice ↔ s*w ∈ (periodPair J).lattice :=
    fun _ => scaled_periodLattice_mem_iff z J
  refine ⟨⟨Units.mk0 s hs,0,0,0⟩, (curve_and_coordinates_of_homothety hs hmem).1, ?_⟩
  intro m n x y hP hp
  obtain ⟨hQ,hq⟩ := affine_toPoint_of_homothety hs hmem
    (periodPair_discriminantNeZero K) (periodPair_discriminantNeZero J) hP hp
  refine ⟨hQ, hq.trans ?_⟩
  exact integral_thirdPeriodPoint z J m n

end
end VasiuICM.StandardModularPeriodUniformization
