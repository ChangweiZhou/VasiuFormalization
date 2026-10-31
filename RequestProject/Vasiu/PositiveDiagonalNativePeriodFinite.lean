import RequestProject.Vasiu.PositiveDiagonalNativePeriodMorphism
import RequestProject.Vasiu.PositiveDiagonalNativeTraceFinite

/-! Finiteness, flatness and surjectivity for the SAME produced original period
morphism package. No comparison of separately chosen existential maps is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativePeriodFiniteElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
local instance nativePeriodFiniteIntegral (J : HodgeDomain) : IsIntegral (projectiveScheme (model J)) :=
  projectiveScheme_isIntegral (model J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)

theorem isFinite : IsFinite M.hom := by
  letI := M.group
  exact positiveDiagonalNativeTrace_isFinite J d hd M.hom M.over_base M.generic

theorem flat : Flat M.hom := by
  letI := M.group
  exact positiveDiagonalNativeTrace_flat J d hd M.hom M.over_base M.generic

theorem surjective : Surjective M.hom := by
  letI := M.group
  exact positiveDiagonalNativeTrace_surjective J d hd M.hom M.over_base M.generic

end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.isFinite
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.flat
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.surjective
