import RequestProject.Vasiu.OriginalActualTailSixLaws
import RequestProject.Vasiu.OriginalActualTailCarrierGeometry

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual original-stage group construction. The six proved laws package the SAME operations and
SAME actual-tail carrier. No connectedness or abelian-scheme claim. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
  {A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing O0)))}
  {X0 : Scheme} {p0 : X0 ⟶ Spec (.of (actualStageRing O0 b))}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom} {j : (Under b)ᵒᵖ}
  (O : A.OriginalActualTailOperationData p0 e he j)

def actualTailCommGroup : CommGroupSchemeOver ((actualTailSpecDiagram O0 b).obj j) where
  carrier := actualTailBaseChangeObj p0 j
  hom := pullback.snd p0 ((actualTailSpecStructure O0 b).app j)
  one := O.one
  inv := O.inv
  mul := O.mul
  one_hom := O.one_hom
  inv_hom := O.inv_hom
  mul_hom := O.mul_hom
  one_mul := O.one_mul
  mul_one := O.mul_one
  inv_mul_cancel := O.inv_mul_cancel
  mul_inv_cancel := O.mul_inv_cancel
  mul_assoc := O.mul_assoc
  mul_comm := O.mul_comm

@[simp] theorem actualTailCommGroup_carrier :
    O.actualTailCommGroup.carrier = actualTailBaseChangeObj p0 j := rfl
@[simp] theorem actualTailCommGroup_hom :
    O.actualTailCommGroup.hom = pullback.snd p0 ((actualTailSpecStructure O0 b).app j) := rfl
@[simp] theorem actualTailCommGroup_one : O.actualTailCommGroup.one = O.one := rfl
@[simp] theorem actualTailCommGroup_inv : O.actualTailCommGroup.inv = O.inv := rfl
@[simp] theorem actualTailCommGroup_mul : O.actualTailCommGroup.mul = O.mul := rfl

theorem actualTailCommGroup_isProper [IsProper p0] : IsProper O.actualTailCommGroup.hom :=
  actualTailCarrier_isProper p0 j

theorem actualTailCommGroup_smooth [Smooth p0] : Smooth O.actualTailCommGroup.hom :=
  actualTailCarrier_smooth p0 j

/-- Literal pullback comparison to the original carrier at the SAME output
index. This is not used to define the descended operations. -/
def actualTailCommGroupFullIso :
    pullback O.actualTailCommGroup.hom ((actualTailSpecCone O0 b).π.app j) ≅ A.carrier :=
  (actualTailBaseChangeProjection_isPullback p0 j).isoPullback.symm ≪≫ e

theorem actualTailCommGroupFullIso_over :
    O.actualTailCommGroupFullIso.inv ≫ pullback.snd _ _ = A.hom := by
  change e.inv ≫ (actualTailBaseChangeProjection_isPullback p0 j).isoPullback.hom ≫
    pullback.snd _ _ = A.hom
  rw [IsPullback.isoPullback_hom_snd]
  exact he

end VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.actualTailCommGroup
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.actualTailCommGroupFullIso_over
