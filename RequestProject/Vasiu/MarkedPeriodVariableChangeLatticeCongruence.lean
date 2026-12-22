import RequestProject.Vasiu.PeriodVariableChangePointCovariance
import RequestProject.Vasiu.StandardModularMarkedPeriodComparison

/-! A marked comparison of the actual period curves forces the corresponding
period arguments to agree modulo the target lattice, for the same C.u. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass StandardModularEllipticLattice
open StandardModularFineLevelThreeScheme WeierstrassCurve

 theorem markedPoint_variableChange_lattice_congruence
    (J K : HodgeDomain) (C : VariableChange ℂ) (hC : C • model J = model K)
    (w z x y x' y' : ℂ)
    (hP : (model J).toAffine.Nonsingular x y)
    (hQ : (model K).toAffine.Nonsingular x' y')
    (hp : Affine.Point.some _ _ hP = uniformizationAddHom J w)
    (hq : Affine.Point.some _ _ hQ = uniformizationAddHom K z)
    (hx : variableChangeX C x = x') (hy : variableChangeY C x y = y') :
    (C.u : ℂ)*w-z ∈ (periodPair K).lattice := by
  obtain ⟨hQ',hscaled⟩ := PeriodLatticeVariableChangeWitness.affine_toPoint_of_variableChange
    (L := periodPair J) (K := periodPair K) C hC
    (periodPair_discriminantNeZero J) (periodPair_discriminantNeZero K) hP hp
  have hpoint : Affine.Point.some _ _ hQ' = Affine.Point.some _ _ hQ := by
    cases hx
    cases hy
    rfl
  have he : uniformizationAddHom K ((C.u : ℂ)*w) = uniformizationAddHom K z :=
    hscaled.symm.trans (hpoint.trans hq)
  apply (uniformizationAddHom_eq_zero_iff K _).1
  rw [map_sub,he,sub_self]

 theorem thirdPeriod_variableChange_lattice_congruence
    (J K : HodgeDomain) (C : VariableChange ℂ) (hC : C • model J = model K)
    (m n a b : ℤ) (x y x' y' : ℂ)
    (hP : (model J).toAffine.Nonsingular x y)
    (hQ : (model K).toAffine.Nonsingular x' y')
    (hp : Affine.Point.some _ _ hP = thirdPeriodPoint J m n)
    (hq : Affine.Point.some _ _ hQ = thirdPeriodPoint K a b)
    (hx : variableChangeX C x = x') (hy : variableChangeY C x y = y') :
    ((C.u : ℂ)*((m : ℂ)+n*StandardModularHodgePeriod.period J) -
      ((a : ℂ)+b*StandardModularHodgePeriod.period K))/3 ∈ (periodPair K).lattice := by
  have h := markedPoint_variableChange_lattice_congruence J K C hC
    (((m : ℂ)+n*StandardModularHodgePeriod.period J)/3)
    (((a : ℂ)+b*StandardModularHodgePeriod.period K)/3)
    x y x' y' hP hQ hp hq hx hy
  convert h using 1 <;> ring

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.markedPoint_variableChange_lattice_congruence
#print axioms VasiuICM.StandardModularPeriodUniformization.thirdPeriod_variableChange_lattice_congruence
