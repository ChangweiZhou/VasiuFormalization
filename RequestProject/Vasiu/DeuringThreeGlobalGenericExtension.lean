import RequestProject.Vasiu.DeuringThreeLocalizedAffineMap
import RequestProject.Vasiu.DeuringThreeTargetElliptic
import RequestProject.Vasiu.NativeCubicLocalizedMapExtension

/-! The actual Deuring degree-three candidate extends globally from its
constructed localized coordinate map. Target ellipticity, source generic
nonvanishing and extension are derived. Pointedness and degree remain
separate obligations, not silently included in this endpoint. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

/-- Opaque ring-map view before changing the local scalar instance. -/
def localizedAffineRingHom : AffineCoordinateRing (targetCurve a b) →+*
    Localization.Away (affineX (sourceCurve a b)) := (localizedAffineMap a b).toRingHom

theorem localizedAffineRingHom_base (r : K) :
    localizedAffineRingHom a b (algebraMap K (AffineCoordinateRing (targetCurve a b)) r) =
      localizedBase a b r := (localizedAffineMap a b).commutes r

theorem localizedAffineRingHom_X :
    localizedAffineRingHom a b (affineX (targetCurve a b)) = outputX a b :=
  localizedAffineMap_X a b

theorem localizedAffineRingHom_Y :
    localizedAffineRingHom a b (affineY (targetCurve a b)) = outputY a b :=
  localizedAffineMap_Y a b

local instance canonicalLocalizationAlgebra :
    Algebra K (Localization.Away (affineX (sourceCurve a b))) :=
  OreLocalization.instAlgebra

/-- Same ring map with the canonical localization scalar structure. -/
def canonicalLocalizedAffineMap : AffineCoordinateRing (targetCurve a b) →ₐ[K]
    Localization.Away (affineX (sourceCurve a b)) where
  __ := localizedAffineRingHom a b
  commutes' r := by
    calc
      localizedAffineRingHom a b
          (algebraMap K (AffineCoordinateRing (targetCurve a b)) r) =
          localizedBase a b r := localizedAffineRingHom_base a b r
      _ = algebraMap K (Localization.Away (affineX (sourceCurve a b))) r := by
        change algebraMap (AffineCoordinateRing (sourceCurve a b))
            (Localization.Away (affineX (sourceCurve a b)))
            (algebraMap K (AffineCoordinateRing (sourceCurve a b)) r) = _
        exact (IsScalarTower.algebraMap_apply K
          (AffineCoordinateRing (sourceCurve a b))
          (Localization.Away (affineX (sourceCurve a b))) r).symm

@[simp] theorem canonicalLocalizedAffineMap_toRingHom :
    (canonicalLocalizedAffineMap a b).toRingHom = localizedAffineRingHom a b := rfl

@[simp] theorem canonicalLocalizedAffineMap_X :
    canonicalLocalizedAffineMap a b (affineX (targetCurve a b)) = outputX a b :=
  localizedAffineRingHom_X a b

@[simp] theorem canonicalLocalizedAffineMap_Y :
    canonicalLocalizedAffineMap a b (affineY (targetCurve a b)) = outputY a b :=
  localizedAffineRingHom_Y a b

theorem exists_globalGenericExtension :
    letI := projectiveScheme_isIntegral (sourceCurve a b)
    ∃ g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b),
      g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b) ∧
      (projectiveScheme (sourceCurve a b)).fromSpecStalk
          (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
        nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
          (canonicalLocalizedAffineMap a b) := by
  letI := target_isElliptic a b
  exact exists_nativeCubicExtension_of_localizedAffineMap
    (sourceCurve a b) (targetCurve a b) (canonicalLocalizedAffineMap a b)

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.exists_globalGenericExtension

#print axioms VasiuICM.DeuringThreeCandidate.canonicalLocalizedAffineMap
#print axioms VasiuICM.DeuringThreeCandidate.canonicalLocalizedAffineMap_toRingHom
