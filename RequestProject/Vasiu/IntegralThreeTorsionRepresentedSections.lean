import RequestProject.Vasiu.IntegralThreeTorsionSchemeSections

/-! The integral coordinate identities in the genuine represented native
group of sections. This is not a transported or artificial group law. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
open WeierstrassCubic
variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R
local notation "G" => projectiveCommGroupScheme (universalCurve R)
local notation "S" => Spec (CommRingCat.of (CoordinateRing R))

def representedSection (k : Fin 4) (s : Bool) : Over.mk (𝟙 S) ⟶ (G).overObj :=
  Over.homMk (coordinateSection R k s) (coordinateSection_over R k s)

@[simp] theorem representedSection_left (k : Fin 4) (s : Bool) :
    (representedSection R k s).left = coordinateSection R k s := rfl

theorem representedSection_negative (k : Fin 4) :
    (representedSection R k false)⁻¹ = representedSection R k true := by
  apply Over.OverMorphism.ext
  exact coordinateSection_negative R k

theorem representedSection_plus :
    representedSection R 0 false * representedSection R 1 false = representedSection R 2 false := by
  apply Over.OverMorphism.ext
  exact coordinateSection_plus R

theorem representedSection_minus :
    representedSection R 0 false * (representedSection R 1 false)⁻¹ = representedSection R 3 false := by
  rw [representedSection_negative]
  apply Over.OverMorphism.ext
  exact coordinateSection_minus R

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.representedSection
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.representedSection_negative
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.representedSection_plus
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.representedSection_minus
