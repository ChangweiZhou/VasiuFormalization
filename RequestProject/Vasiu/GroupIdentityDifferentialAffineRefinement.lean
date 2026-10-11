import RequestProject.Vasiu.GroupIdentityDifferentialPointRefinement
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodAffinePullbackDescent

/-! Compatibility of the canonical comparisons on genuine affine pullbacks. -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw
open VasiuICM.AffineModuleSections

variable {R : Type u} [CommRing R]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

/-- The affine scalar tower and points come from the original carrier. -/
theorem identityAffineComparisonIso_refinement
    {U V : G.AffineZariskiSite} (i : V ⟶ U) :
    (refinementIso i g.kaehler).hom ≫ (LG.identityAffineComparisonIso V).hom =
      (Scheme.Modules.pullback (refinement i)).map
        (LG.identityAffineComparisonIso U).hom ≫
          (refinementIso i ((Scheme.Modules.pullback g).obj LG.identityDifferentials)).hom := by
  let j : V.toOpens ⟶ U.toOpens :=
    (Scheme.AffineZariskiSite.toOpensFunctor G).map i
  letI := g.sectionsAlgebra U.toOpens
  letI := g.sectionsAlgebra V.toOpens
  letI : Algebra Γ(G, U.toOpens) Γ(G, V.toOpens) :=
    (G.presheaf.map j.op).hom.toAlgebra
  letI : IsScalarTower R Γ(G, U.toOpens) Γ(G, V.toOpens) :=
    AnthropicKaehlerBaseChange.isScalarTower_sectionsAlgebra_map g j.le
  exact LG.identityPullbackComparisonIso_refinement_presented
    (affineChartPoint g U) (affineChartPoint g V)
    (affineChartPoint_refinement g i) (refinement_fromSpec i)
    (refinementIso i g.kaehler)
    (refinementIso i ((Scheme.Modules.pullback g).obj LG.identityDifferentials))
    (LG.identityAffineComparisonIso U) (LG.identityAffineComparisonIso V)
    rfl rfl rfl rfl

end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityAffineComparisonIso_refinement
