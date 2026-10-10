import RequestProject.Vasiu.StandardModularDistinguishedDrinfeldBasis
import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum

/-! # The distinguished point of the actual level-three functor

This is the original ordered coordinate marking, bundled as a point of the
existing intrinsic Drinfeld functor. It can be supplied to the proved
compatible-marking fibre and tower constructors without choosing a new basis.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- The prescribed original marking as a point of the actual represented functor. -/
def distinguishedDrinfeldPoint :
    (projectiveCommGroupScheme (universalCurve R)).DrinfeldPoints 3 (CoordinateRing R) := by
  let t := Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (CoordinateRing R)))
  have ht : t = 𝟙 (Spec (CommRingCat.of (CoordinateRing R))) := by
    change Spec.map (𝟙 (CommRingCat.of (CoordinateRing R))) = _
    exact Spec.map_id _
  let P : SchemeHomOver t (projectiveCommGroupScheme (universalCurve R)).hom :=
    ⟨(firstDistinguishedSection R).1, (firstDistinguishedSection R).2.trans ht.symm⟩
  let Q : SchemeHomOver t (projectiveCommGroupScheme (universalCurve R)).hom :=
    ⟨(secondDistinguishedSection R).1, (secondDistinguishedSection R).2.trans ht.symm⟩
  refine ⟨(P, Q), ?_⟩
  change (projectiveCommGroupScheme (universalCurve R)).IsDrinfeldBasisOver 3 t P Q
  have htransport
      (s : Spec (CommRingCat.of (CoordinateRing R)) ⟶
        Spec (CommRingCat.of (CoordinateRing R)))
      (hs : s = 𝟙 (Spec (CommRingCat.of (CoordinateRing R)))) :
      (projectiveCommGroupScheme (universalCurve R)).IsDrinfeldBasisOver 3 s
        ⟨(firstDistinguishedSection R).1, (firstDistinguishedSection R).2.trans hs.symm⟩
        ⟨(secondDistinguishedSection R).1, (secondDistinguishedSection R).2.trans hs.symm⟩ := by
    subst s
    exact distinguishedSections_isDrinfeldBasis R
  exact htransport t ht

@[simp] theorem distinguishedDrinfeldPoint_first :
    (distinguishedDrinfeldPoint R).1.1.1 = (firstDistinguishedSection R).1 := rfl

@[simp] theorem distinguishedDrinfeldPoint_second :
    (distinguishedDrinfeldPoint R).1.2.1 = (secondDistinguishedSection R).1 := rfl

end VasiuICM.StandardModularIntegralLevelThree
