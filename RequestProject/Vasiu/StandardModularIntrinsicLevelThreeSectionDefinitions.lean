import RequestProject.Vasiu.StandardModularFineLevelThreeGroupLaw
import RequestProject.Vasiu.WeierstrassCubicAffineSectionAddition

/-! # The nine actual universal projective sections -/
noncomputable section
namespace VasiuICM.StandardModularFineLevelThreeScheme
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic

local instance : universalCurve.IsElliptic := universalCurve_isElliptic
local instance : DistribMulAction CoordinateRing CoordinateRing :=
  (Semiring.toModule : Module CoordinateRing CoordinateRing).toDistribMulAction

def universalSectionAlg (i : Fin 4 × Bool) :
    AffineCoordinateRing universalCurve →ₐ[CoordinateRing] CoordinateRing where
  __ := negationAffineLift universalCurve (RingHom.id CoordinateRing) (secX i) (secY i)
    (by simpa only [WeierstrassCurve.map_id] using! sectionEquation i.1 i.2)
  commutes' a := by
    change negationAffineLift universalCurve (RingHom.id CoordinateRing) (secX i) (secY i)
      _ (algebraMap CoordinateRing (AffineCoordinateRing universalCurve) a) = a
    rw [negationAffineLift_base]
    rfl

@[simp] theorem universalSectionAlg_X (i : Fin 4 × Bool) :
    universalSectionAlg i (affineX universalCurve) = secX i := by
  change negationAffineLift universalCurve (RingHom.id CoordinateRing) (secX i) (secY i)
    (by simpa only [WeierstrassCurve.map_id] using! sectionEquation i.1 i.2)
    (affineX universalCurve) = secX i
  exact negationAffineLift_X ..

@[simp] theorem universalSectionAlg_Y (i : Fin 4 × Bool) :
    universalSectionAlg i (affineY universalCurve) = secY i := by
  change negationAffineLift universalCurve (RingHom.id CoordinateRing) (secX i) (secY i)
    (by simpa only [WeierstrassCurve.map_id] using! sectionEquation i.1 i.2)
    (affineY universalCurve) = secY i
  exact negationAffineLift_Y ..

def universalProjectiveSection (i : SecIdx) :
    Spec (CommRingCat.of CoordinateRing) ⟶ projectiveScheme universalCurve := match i with
  | Sum.inl _ => yOriginSection universalCurve
  | Sum.inr i => affineAlgSection universalCurve (universalSectionAlg i)

@[reassoc] theorem universalProjectiveSection_over (i : SecIdx) :
    universalProjectiveSection i ≫ structureMorphism universalCurve = 𝟙 _ := by
  cases i with
  | inl u => exact yOriginSection_over universalCurve
  | inr i => exact affineAlgSection_over universalCurve (universalSectionAlg i)

def universalProjectiveSectionPair (i j : SecIdx) :
    Spec (CommRingCat.of CoordinateRing) ⟶
      pullback (structureMorphism universalCurve) (structureMorphism universalCurve) :=
  pullback.lift (universalProjectiveSection i) (universalProjectiveSection j)
    ((universalProjectiveSection_over i).trans (universalProjectiveSection_over j).symm)

end VasiuICM.StandardModularFineLevelThreeScheme
