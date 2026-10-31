import RequestProject.Vasiu.PeriodNativeFiniteTranslationTrace

/-! The actual zero-at-origin normalization constant
of each native point is the represented totalized ℘ value, including lattice
points. This is used when evaluating the genuine regular-open finite trace. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic

 theorem periodNative_affinePointXOrZero (J : HodgeDomain) (z : ℂ) :
    affinePointXOrZero (model J) (uniformizationAddHom J z) =
      (periodPair J).weierstrassP z := by
  by_cases hz : z ∈ (periodPair J).lattice
  · rw [(uniformizationAddHom_eq_zero_iff J z).mpr hz]
    exact ((periodPair J).weierstrassP_coe ⟨z,hz⟩).symm
  · change affinePointXOrZero (model J)
      ((periodPair J).toPoint (periodPair_discriminantNeZero J) z) = _
    rw [(periodPair J).toPoint_of_notMem (periodPair_discriminantNeZero J) hz]
    rfl

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNative_affinePointXOrZero
