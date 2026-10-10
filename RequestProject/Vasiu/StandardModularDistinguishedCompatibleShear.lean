import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleShearScheme
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleLevel

/-! # The literal coefficient-three action on the original distinguished fibres

The original universal curve, coordinate marking and representing packages
are retained. At every invertible level divisible by three, the forward
action is `(P,Q) ↦ (P+3Q,Q)` and the inverse coefficient is `n-3`.
All point identities hold over arbitrary algebras of the original coefficient ring.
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

/-- The actual coefficient-three equivalence preserves the original prescribed marking. -/
def shearThreeEquiv (i : Level R) (T : Type)
    [CommRing T] [Algebra (CoordinateRing R) T] : Points R i T ≃ Points R i T :=
  CommGroupSchemeOver.compatibleDrinfeldPointShearEquiv
    (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R))
    (by decide : 2 ≤ 3) i.1.two_le i.2 (distinguishedDrinfeldPoint R) T

@[simp] theorem shearThreeEquiv_first (i : Level R)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R i T) :
    (shearThreeEquiv R i T x).1.1.1 =
      (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R)).toAnthropicRelativeGroupLaw.linCombOver
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
        x.1.1.1 x.1.1.2 1 3 := rfl

@[simp] theorem shearThreeEquiv_second (i : Level R)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R i T) :
    (shearThreeEquiv R i T x).1.1.2 = x.1.1.2 := rfl

@[simp] theorem shearThreeEquiv_symm_first (i : Level R)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R i T) :
    ((shearThreeEquiv R i T).symm x).1.1.1 =
      (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R)).toAnthropicRelativeGroupLaw.linCombOver
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
        x.1.1.1 x.1.1.2 1 (i.1.val - 3) := rfl

/-- The equivalence is natural in every algebra over the original coefficient ring. -/
theorem shearThreeEquiv_map (i : Level R)
    {T T' : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    [CommRing T'] [Algebra (CoordinateRing R) T']
    (φ : T →ₐ[CoordinateRing R] T') (x : Points R i T) :
    shearThreeEquiv R i T' (pointMap R i φ x) =
      pointMap R i φ (shearThreeEquiv R i T x) :=
  CommGroupSchemeOver.compatibleDrinfeldPointShearEquiv_map
    (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R))
    (by decide : 2 ≤ 3) i.1.two_le i.2 (distinguishedDrinfeldPoint R) φ x

/-- An automorphism of the original actual distinguished fibre, using its existing packages. -/
def shearThreeIso (i : Level R) : fibre R i ≅ fibre R i :=
  CommGroupSchemeOver.drinfeldCompatibleLevelShearIso
    (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R))
    (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1)

@[reassoc] theorem shearThreeIso_over (i : Level R) :
    (shearThreeIso R i).hom ≫ struct R i = struct R i :=
  CommGroupSchemeOver.drinfeldCompatibleLevelShearIso_over
    (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R))
    (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1)

/-- On every classified point the original fibre automorphism is literally the shear by three. -/
theorem pointEquiv_shearThree (i : Level R)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T] (x : Points R i T) :
    (pointEquiv R i T (shearThreeEquiv R i T x)).val =
      (pointEquiv R i T x).val ≫ (shearThreeIso R i).hom :=
  CommGroupSchemeOver.compatibleDrinfeldPointToFibre_shear
    (AbelianSchemeCore.toCommGroupSchemeOver (universalAbelianScheme R))
    (by decide : 2 ≤ 3) i.1.two_le i.2
    (distinguishedDrinfeldPoint R) (universalJInvariant R)
    (universalDrinfeldPackage R (baseLevel R).1) (universalDrinfeldPackage R i.1) x

end VasiuICM.StandardModularDistinguishedCompatible
