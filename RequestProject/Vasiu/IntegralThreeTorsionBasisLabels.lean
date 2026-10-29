import RequestProject.Vasiu.IntegralThreeTorsionRepresentedCubes
import RequestProject.Vasiu.NineSectionGroupLabels
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Exact row-major Drinfeld tuple labels in the actual native section group.
The cube identities come from the literal intrinsic kernel component
factorization, not a torsion or basis hypothesis. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
open WeierstrassCubic
variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R
local notation "G" => projectiveCommGroupScheme (universalCurve R)
local notation "S" => Spec (CommRingCat.of (CoordinateRing R))

def labeledRepresentedSection : Unit ⊕ (Fin 4 × Bool) → (Over.mk (𝟙 S) ⟶ (G).overObj)
  | .inl _ => 1
  | .inr i => representedSection R i.1 i.2

theorem labeledRepresentedSection_basis
    (i : Fin 9) :
    labeledRepresentedSection R (nineSectionIndex i) =
      (representedSection R 0 false)^(i.val/3) *
      (representedSection R 1 false)^(i.val%3) := by
  apply nineSectionGroupLabels _ _ (representedSection_cube R 0 false)
    (representedSection_cube R 1 false) _ rfl rfl rfl
  · exact (representedSection_plus R).symm
  · exact (representedSection_minus R).symm
  · intro k
    exact (representedSection_negative R k).symm

theorem labeledRepresentedSection_basisTuple
    (i : Fin (3*3)) :
    (labeledRepresentedSection R (nineSectionIndex i)).left =
      (G).toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 S)
        (overHomToSchemeHomOver (representedSection R 0 false))
        (overHomToSchemeHomOver (representedSection R 1 false)) i := by
  have h := (G).toAnthropicRelativeGroupLaw_linComb (𝟙 S)
    (overHomToSchemeHomOver (representedSection R 0 false))
    (overHomToSchemeHomOver (representedSection R 1 false)) (i.val/3) (i.val%3)
  simp only [schemeHomOverToOverHom_overHomToSchemeHomOver] at h
  rw [labeledRepresentedSection_basis R i, ← h]
  rfl

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.labeledRepresentedSection_basis
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.labeledRepresentedSection_basisTuple
