import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleShearTransitions
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleShear
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleTower

/-! # The coefficient-three automorphism of the original distinguished tower

The same forward shear by three commutes with all the already constructed
transitions between the original distinguished fibres. Consequently these
actual fibre automorphisms form a natural automorphism of the existing scheme
diagram, without any identification with an independently defined generic model.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

variable (R : Type) [CommRing R]

local instance : SmoothOfRelativeDimension 1
    (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R)).hom :=
  projectiveCurveToBase_smoothOfRelativeDimension R

local instance (i : UnitDrinfeldLevel R) :
    Etale ((AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R)).torsion i.val).hom :=
  universalAbelianScheme_torsion_etale R i.val i.isUnit

local instance :
    Etale ((AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R)).torsion 3).hom :=
  universalAbelianScheme_torsion_etale R 3 (coordinateThree_isUnit R)

/-- On actual compatible bases, every transition commutes with the same shear by three. -/
theorem lower_shearThreeEquiv {i j : Level R} (hij : i ≤ j)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R j T) :
    lower R hij (shearThreeEquiv R j T x) =
      shearThreeEquiv R i T (lower R hij x) :=
  CommGroupSchemeOver.compatibleDrinfeldPointLower_shear
    (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R))
    (by decide : 2 ≤ 3) i.1.two_le j.1.two_le i.2 hij (distinguishedDrinfeldPoint R) x

/-- The original distinguished-fibre transition intertwines the actual scheme automorphisms. -/
@[reassoc] theorem shearThreeIso_transition {i j : Level R} (hij : i ≤ j) :
    (shearThreeIso R j).hom ≫ transition R hij =
      transition R hij ≫ (shearThreeIso R i).hom :=
  CommGroupSchemeOver.drinfeldCompatibleLevelShearIso_transition
    (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R))
    (by decide : 2 ≤ 3) i.1.two_le j.1.two_le i.2 hij
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1)
    (universalDrinfeldPackage R i.1) (universalDrinfeldPackage R j.1)

/-- A natural automorphism of the already constructed original marked scheme tower. -/
def shearThreeDiagramIso : diagram R ≅ diagram R :=
  NatIso.ofComponents (fun i => shearThreeIso R i.unop) (by
    intro i j f
    exact (shearThreeIso_transition R (leOfHom f.unop)).symm)

@[simp] theorem shearThreeDiagramIso_hom_app (i : (Level R)ᵒᵖ) :
    (shearThreeDiagramIso R).hom.app i = (shearThreeIso R i.unop).hom := rfl

end VasiuICM.StandardModularDistinguishedCompatible
