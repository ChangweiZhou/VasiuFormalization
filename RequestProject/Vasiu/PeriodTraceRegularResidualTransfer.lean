import RequestProject.Vasiu.PositiveDiagonalPeriodTraceCoordinates
import RequestProject.Vasiu.FiniteTypeDomainComplexEvaluationDetection

/-! Conditional helper. Narrow analytic-to-algebraic residual transfer.
This proves an equation in an actual finite-type regular-open ring from
individual coordinate readbacks, NOT from an assumed target equation.
The common-open producer and its coordinate readbacks remain separate work. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass

 theorem periodTrace_regular_coordinate_equation
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d)
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (X Y : A)
    (hreadback : ∀ f : A →ₐ[ℂ] ℂ, ∃ z : ℂ,
      (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd) ∧
      f X = positiveDiagonalPeriodTraceX J d z ∧
      f Y = positiveDiagonalPeriodTraceY J d z) :
    Y^2 = X^3 + algebraMap ℂ A (model (positiveDiagonalPeriodHodge J d hd)).a₄ * X +
      algebraMap ℂ A (model (positiveDiagonalPeriodHodge J d hd)).a₆ := by
  apply sub_eq_zero.mp
  apply finiteTypeDomain_eq_zero_of_all_algHom ℂ A
  intro f
  obtain ⟨z,hz,hx,hy⟩ := hreadback f
  simpa only [map_sub,map_add,map_mul,map_pow,AlgHom.commutes,hx,hy] using!
    sub_eq_zero.mpr (positiveDiagonalPeriodTrace_on_target J d hd z hz)

/-- Mapping this actual section equation to the original generic stalk does
not need a new assumption of analytic algebraicity or a field embedding. -/
 theorem periodTrace_regular_coordinate_equation_map
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d)
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (F : Type*) [CommRing F] (g : A →+* F) (X Y : A)
    (hreadback : ∀ f : A →ₐ[ℂ] ℂ, ∃ z : ℂ,
      (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd) ∧
      f X = positiveDiagonalPeriodTraceX J d z ∧
      f Y = positiveDiagonalPeriodTraceY J d z) :
    (g Y)^2 = (g X)^3 + g (algebraMap ℂ A
      (model (positiveDiagonalPeriodHodge J d hd)).a₄) * g X +
      g (algebraMap ℂ A (model (positiveDiagonalPeriodHodge J d hd)).a₆) := by
  simpa only [map_add,map_mul,map_pow] using! congrArg g
    (periodTrace_regular_coordinate_equation J d hd A X Y hreadback)

end VasiuICM.StandardModularPeriodUniformization

#print axioms VasiuICM.StandardModularPeriodUniformization.periodTrace_regular_coordinate_equation
#print axioms VasiuICM.StandardModularPeriodUniformization.periodTrace_regular_coordinate_equation_map
