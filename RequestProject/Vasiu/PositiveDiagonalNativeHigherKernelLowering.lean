import RequestProject.Vasiu.PositiveDiagonalNativeCyclicQuotientComparison
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent

/-! Actual ordered higher period sections lower to the original degree-d
kernel basis. The higher level is d*(3*N), with the SAME native [N],[3]. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeHigherLoweringElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)

/-- Simultaneous original-section nsmul readback, retaining original period z. -/
theorem periodNativeSection_lower (J : HodgeDomain) (d r : ℕ) (hd : 0 < d) (hr : 0 < r) (z : ℂ) :
    (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r
      (affinePointToSection (model J) (uniformizationAddHom J (z/(d*r:ℕ)))) =
    affinePointToSection (model J) (uniformizationAddHom J (z/(d:ℂ))) := by
  rw [affinePointToSection_nsmul,← map_nsmul]
  congr 2
  simp only [nsmul_eq_mul,Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd),Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)]
  <;> ring

theorem periodNativeHigherKernelFirst_lower (J : HodgeDomain) (d N : ℕ)
    (hd : 0 < d) (hN : 0 < N) :
    nativeCyclicHigherKernelFirst (model J) N
      (periodNativeFirstSection J (d*(3*N)) (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))) =
      periodNativeFirstSection J d hd := by
  rw [nativeCyclicHigherKernelFirst,periodNativeFirstSection_readback,
    affinePointToSection_nsmul,affinePointToSection_nsmul,periodNativeFirstSection_readback]
  rw [← mul_nsmul, Nat.mul_comm N 3]
  change affinePointToSection (model J) ((3*N) • uniformizationAddHom J (1/((d*(3*N):ℕ):ℂ))) = _
  simpa only [affinePointToSection_nsmul] using!
    periodNativeSection_lower J d (3*N) hd (Nat.mul_pos (by decide) hN) 1

theorem periodNativeHigherKernelSecond_lower (J : HodgeDomain) (d N : ℕ)
    (hd : 0 < d) (hN : 0 < N) :
    nativeCyclicHigherKernelSecond (model J) N
      (periodNativeSecondSection J (d*(3*N)) (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))) =
      periodNativeSecondSection J d hd := by
  rw [nativeCyclicHigherKernelSecond,periodNativeSecondSection_readback,
    affinePointToSection_nsmul,affinePointToSection_nsmul,periodNativeSecondSection_readback]
  rw [← mul_nsmul, Nat.mul_comm N 3]
  change affinePointToSection (model J) ((3*N) • uniformizationAddHom J (period J/((d*(3*N):ℕ):ℂ))) = _
  simpa only [affinePointToSection_nsmul] using!
    periodNativeSection_lower J d (3*N) hd (Nat.mul_pos (by decide) hN) (period J)
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeHigherKernelFirst_lower
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeHigherKernelSecond_lower
