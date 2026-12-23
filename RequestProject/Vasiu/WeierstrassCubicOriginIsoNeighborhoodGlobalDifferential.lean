import RequestProject.Vasiu.GroupIdentityDifferentialAffineRefinement
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodAffinePullbackDescent
import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge
import RequestProject.Crystalline.AbelianSchemeCore

/-! # The actual global identity differential comparison

The canonical affine comparisons descend on the original group carrier.
The final abelian-scheme endpoint assumes only the original carrier and
smooth relative dimension one; no frame, differential isomorphism or
Weierstrass presentation is supplied.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

open VasiuICM.AffineModuleSections

/-- The differential comparison is an isomorphism on the original carrier,
constructed from the original group law and smooth relative dimension one. -/
def globalIdentityDifferentialComparisonIso :
    g.kaehler ≅ (Scheme.Modules.pullback g).obj LG.identityDifferentials :=
  globalIso g.kaehler ((Scheme.Modules.pullback g).obj LG.identityDifferentials)
    LG.identityAffineComparisonIso (fun i => LG.identityAffineComparisonIso_refinement i)

end GoodReductionJacobian.RelativeGroupLaw

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem toAnthropicRelativeGroupLaw_identitySection :
    G.toAnthropicRelativeGroupLaw.identitySection = G.one := by
  change (1 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ G.overObj).left = G.one
  rw [G.one_over_left]
  -- Mathlib v4.31: `Over.mk_hom` no longer rewrites here; the identity is definitional.
  exact Category.id_comp
    (show Spec (CommRingCat.of R) ⟶ G.carrier from G.one)

/-- The comparison uses the literal identity section of the original
commutative group scheme. -/
def identityDifferentialComparisonIso [SmoothOfRelativeDimension 1 G.hom] :
    G.hom.kaehler ≅ (Scheme.Modules.pullback G.hom).obj
      ((Scheme.Modules.pullback G.one).obj G.hom.kaehler) :=
  G.toAnthropicRelativeGroupLaw.globalIdentityDifferentialComparisonIso ≪≫
    (Scheme.Modules.pullback G.hom).mapIso
      ((Scheme.Modules.pullbackCongr G.toAnthropicRelativeGroupLaw_identitySection).app
        G.hom.kaehler)

end VasiuICM.CommGroupSchemeOver

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))

/-- A relative-dimension-one abelian scheme has the actual differential
comparison, with no chosen differential data among the inputs. -/
def identityDifferentialComparisonIso [SmoothOfRelativeDimension 1 A.hom] :
    A.hom.kaehler ≅ (Scheme.Modules.pullback A.hom).obj
      ((Scheme.Modules.pullback A.one).obj A.hom.kaehler) :=
  A.toCommGroupSchemeOver.identityDifferentialComparisonIso

end VasiuICM.AbelianSchemeCore

#print axioms GoodReductionJacobian.RelativeGroupLaw.globalIdentityDifferentialComparisonIso
#print axioms VasiuICM.CommGroupSchemeOver.identityDifferentialComparisonIso
#print axioms VasiuICM.AbelianSchemeCore.identityDifferentialComparisonIso
