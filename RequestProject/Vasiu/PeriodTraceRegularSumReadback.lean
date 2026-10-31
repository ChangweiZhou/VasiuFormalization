import RequestProject.Vasiu.PositiveDiagonalPeriodTraceCoordinates

/-! Algebraic finite sum readback, with the d⁻²/d⁻³
scalars required by the fixed target period dτ. The families will be supplied
by actual translated coordinate sections on the common affine open. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
variable (J : HodgeDomain) (d : ℕ)
variable {A : Type*} [CommRing A] [Algebra ℂ A]

 def periodRegularTraceX (x : Fin d → A) : A :=
  algebraMap ℂ A ((d:ℂ)⁻¹^2) *
    ((∑ k, x k) - algebraMap ℂ A
      (∑ k : Fin d, (periodPair J).weierstrassP ((k.val:ℂ)/(d:ℂ))))

 def periodRegularTraceY (y : Fin d → A) : A :=
  algebraMap ℂ A ((d:ℂ)⁻¹^3) * ∑ k, y k

 theorem periodRegularTraceX_readback (hd : 0 < d) (x : Fin d → A)
    (f : A →ₐ[ℂ] ℂ) (z : ℂ)
    (hx : ∀ k, f (x k) = (periodPair J).weierstrassP (z+(k.val:ℂ)/(d:ℂ))) :
    f (periodRegularTraceX J d x) = positiveDiagonalPeriodTraceX J d z := by
  simp only [periodRegularTraceX,map_mul,map_sub,map_sum,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,hx,
    positiveDiagonalPeriodTraceX,positiveDiagonalPeriodTrace_eq_sum J d hd]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

 theorem periodRegularTraceY_readback (y : Fin d → A)
    (f : A →ₐ[ℂ] ℂ) (z : ℂ)
    (hy : ∀ k, f (y k) = (periodPair J).derivWeierstrassP (z+(k.val:ℂ)/(d:ℂ))/2) :
    f (periodRegularTraceY d y) = positiveDiagonalPeriodTraceY J d z := by
  simp only [periodRegularTraceY,map_mul,map_sum,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,hy,
    positiveDiagonalPeriodTraceY,positiveDiagonalPeriodDerivativeTrace]
  rw [← Finset.sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodRegularTraceX_readback
#print axioms VasiuICM.StandardModularPeriodUniformization.periodRegularTraceY_readback
