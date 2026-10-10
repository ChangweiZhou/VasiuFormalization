import RequestProject.Reuse.AnthropicIdentityDifferentialComparison
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-! # The actual identity comparison on affine charts of the original carrier

The target is normalized to the pullback of one fixed module on the original
group carrier. The affine points are the genuine `IsAffineOpen.fromSpec`
inclusions, with their base-ring structures induced by the original map.
-/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

/-- Both endpoints are now pullbacks of fixed modules on `G`. -/
def identityPullbackComparisonIso [SmoothOfRelativeDimension 1 g]
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    (Scheme.Modules.pullback a.1).obj g.kaehler ≅
      (Scheme.Modules.pullback a.1).obj
        ((Scheme.Modules.pullback g).obj LG.identityDifferentials) :=
  LG.identityDifferentialComparisonIso a ≪≫
    (Scheme.Modules.pullbackCongr a.2).symm.app LG.identityDifferentials ≪≫
    (Scheme.Modules.pullbackComp a.1 g).symm.app LG.identityDifferentials

variable (g)

theorem affine_fromSpec_over (U : G.AffineZariskiSite) :
    letI := g.sectionsAlgebra U.toOpens
    U.2.fromSpec ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R Γ(G, U.toOpens))) := by
  letI := g.sectionsAlgebra U.toOpens
  change U.2.fromSpec ≫ g =
    Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appLE ⊤ U.toOpens le_top)
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec g
    (isAffineOpen_top (Spec (CommRingCat.of R))) U.2 le_top).symm

/-- The actual affine chart, regarded as a point of the original group
over the induced scalar algebra. -/
def affineChartPoint (U : G.AffineZariskiSite) :
    letI := g.sectionsAlgebra U.toOpens
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R Γ(G, U.toOpens)))) g :=
  letI := g.sectionsAlgebra U.toOpens
  ⟨U.2.fromSpec, affine_fromSpec_over g U⟩

theorem affineChartPoint_refinement {U V : G.AffineZariskiSite} (i : V ⟶ U) :
    letI := g.sectionsAlgebra U.toOpens
    letI := g.sectionsAlgebra V.toOpens
    letI : Algebra Γ(G, U.toOpens) Γ(G, V.toOpens) :=
      (G.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor G).map i).op).hom.toAlgebra
    letI : IsScalarTower R Γ(G, U.toOpens) Γ(G, V.toOpens) :=
      AnthropicKaehlerBaseChange.isScalarTower_sectionsAlgebra_map g
        ((Scheme.AffineZariskiSite.toOpensFunctor G).map i).le
    refinedTranslationPoint (C := Γ(G, V.toOpens)) (affineChartPoint g U) =
      affineChartPoint g V := by
  apply Subtype.ext
  exact U.2.map_fromSpec V.2 ((Scheme.AffineZariskiSite.toOpensFunctor G).map i).op

variable {g}

/-- The saved comparison specialized to every original affine chart. -/
def identityAffineComparisonIso [SmoothOfRelativeDimension 1 g]
    (U : G.AffineZariskiSite) :
    (Scheme.Modules.pullback U.2.fromSpec).obj g.kaehler ≅
      (Scheme.Modules.pullback U.2.fromSpec).obj
        ((Scheme.Modules.pullback g).obj LG.identityDifferentials) :=
  letI := g.sectionsAlgebra U.toOpens
  LG.identityPullbackComparisonIso (affineChartPoint g U)

end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.affine_fromSpec_over
#print axioms GoodReductionJacobian.RelativeGroupLaw.identityAffineComparisonIso
