import RequestProject.Foundations.IntegralInverseLimit
import RequestProject.Conditional.LevelProjectionProEtale

/-!
# Integrality from actual pro-finite etale presentations

Va3's compact projections are limits of finite etale levels, rather than
finite morphisms themselves. The general integral-limit theorem proves their
integrality from these actual finite stages. The existing weak pro-etale
interface and finite-transition refinement are not treated as asserting stage
finiteness; every use supplies the actual finite-stage proof.

For the actual compact-open level system the finite-stage hypothesis is a
theorem of its smooth tower data, and the projection-integrality theorem has
no additional source assumption.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
namespace ProEtale

/-- A realized tower of actually finite stages is integral over its base.
This uses the stage finiteness, not merely finiteness of transition maps. -/
theorem ProEtaleRealization.structureMorphism_integral_of_finiteStages
    {Y : Scheme.{u}} {T : FiniteEtaleTower Y} (R : ProEtaleRealization T)
    (hfinite : ∀ i, IsFinite (T.toBase i)) : IsIntegralHom R.structureMorphism := by
  haveI : ∀ i, IsIntegralHom (T.overDiagram.obj i).hom := fun i => by
    haveI := hfinite i.unop
    change IsIntegralHom (T.toBase i.unop)
    infer_instance
  exact IntegralInverseLimit.isIntegralHom_of_isLimit T.overDiagram R.cone R.isLimit

/-- An actual pro-finite etale presentation proves integrality of its
specified projection. No integrality conclusion is added as a field. -/
theorem VasiuProEtaleCoverData.integral_of_finiteStages
    {X Y : Scheme.{u}} {f : X ⟶ Y} (D : VasiuProEtaleCoverData f)
    (hfinite : ∀ i, IsFinite (D.tower.toBase i)) : IsIntegralHom f := by
  haveI := D.realization.structureMorphism_integral_of_finiteStages hfinite
  rw [← D.iso_hom_structureMorphism]
  infer_instance

end ProEtale
namespace FiniteLevel
variable {Gamma : Type u} [Group Gamma] [TopologicalSpace Gamma]
  [IsTopologicalGroup Gamma] {S M : Scheme.{u}} {f : M ⟶ S}
  {rho : HeckeAction Gamma f} (D : FiniteLevelSystem rho)

/-- The actual all-level projection to a smooth finite level is integral:
the level tower has genuinely finite stages and the all-level model realizes
its limit. The all-level morphism need not be of finite type. -/
theorem proj_integral {H : CompactOpenSubgroup Gamma}
    (hD : IsSmoothLevelTower D H) (hlim : IsLimitOfLevels D) :
    IsIntegralHom (D H).proj := by
  let P := finiteTransitionPresentation_proj D hD hlim
  apply P.toVasiuProEtaleCoverData.integral_of_finiteStages
  intro i
  exact hD.finite i.2 le_rfl

/-- Integrality at every level below the smooth base level. -/
theorem proj_integral_of_le {H0 H : CompactOpenSubgroup Gamma}
    (hD : IsSmoothLevelTower D H0) (hlim : IsLimitOfLevels D)
    (hH : H.toSubgroup ≤ H0.toSubgroup) : IsIntegralHom (D H).proj :=
  proj_integral D (hD.mono D hH) hlim
end FiniteLevel
end VasiuICM
#print axioms VasiuICM.ProEtale.VasiuProEtaleCoverData.integral_of_finiteStages
#print axioms VasiuICM.FiniteLevel.proj_integral
