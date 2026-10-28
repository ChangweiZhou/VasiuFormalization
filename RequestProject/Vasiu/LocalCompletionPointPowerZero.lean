import RequestProject.Vasiu.LocalCompletionPointResidueEquiv
import RequestProject.Vasiu.CoefficientCompletedFamilyPowerRestriction

/-! Exact localized-completion residue map to the SAME zeroth coefficient
quotient used by the projective formal-functions tower. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B]

def localCompletionPowerZeroResidueEquiv :
    (B ⧸ (IsLocalRing.maximalIdeal B)^(0+1)) ≃+*
      (B ⧸ IsLocalRing.maximalIdeal B) := Ideal.quotEquivOfEq (by simp)

def localCompletionPointPowerZeroMap : LocalCompletionPointRing B →+*
    (B ⧸ (IsLocalRing.maximalIdeal B)^(0+1)) :=
  (localCompletionPowerZeroResidueEquiv B).symm.toRingHom.comp
    (localCompletionPointResidueMap B)

theorem localCompletionPointPowerZeroMap_completion (x : LocalMaximalCompletion B) :
    localCompletionPointPowerZeroMap B
      (algebraMap (LocalMaximalCompletion B) (LocalCompletionPointRing B) x) =
      AdicCompletion.evalₐ (IsLocalRing.maximalIdeal B) (0+1) x := by
  apply (localCompletionPowerZeroResidueEquiv B).injective
  change localCompletionPowerZeroResidueEquiv B
    ((localCompletionPowerZeroResidueEquiv B).symm
      (localCompletionPointResidueMap B
        (algebraMap (LocalMaximalCompletion B) (LocalCompletionPointRing B) x))) = _
  rw [RingEquiv.apply_symm_apply,localCompletionPointResidueMap_completion]
  rfl

theorem localCompletionPointPowerZeroMap_surjective :
    Function.Surjective (localCompletionPointPowerZeroMap B) :=
  (localCompletionPowerZeroResidueEquiv B).symm.surjective.comp
    (localCompletionPointResidueMap_surjective B)

def localCompletionPointSpecMap :
    Spec (.of (LocalCompletionPointRing B)) ⟶ Spec (.of (LocalMaximalCompletion B)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (LocalMaximalCompletion B) (LocalCompletionPointRing B)))

def localCompletionPointPowerZeroSpecMap :
    Spec (.of (B ⧸ (IsLocalRing.maximalIdeal B)^(0+1))) ⟶
      Spec (.of (LocalCompletionPointRing B)) :=
  Spec.map (CommRingCat.ofHom (localCompletionPointPowerZeroMap B))

@[reassoc] theorem localCompletionPointPowerZeroSpecMap_completion :
    localCompletionPointPowerZeroSpecMap B ≫ localCompletionPointSpecMap B =
      coefficientCompletedPowerBaseRestriction (IsLocalRing.maximalIdeal B) 0 := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg (fun f : LocalMaximalCompletion B →+*
    (B ⧸ (IsLocalRing.maximalIdeal B)^(0+1)) => Spec.map (CommRingCat.ofHom f))
  ext x
  exact localCompletionPointPowerZeroMap_completion B x

end VasiuICM
#print axioms VasiuICM.localCompletionPointPowerZeroMap_completion
#print axioms VasiuICM.localCompletionPointPowerZeroMap_surjective
#print axioms VasiuICM.localCompletionPointPowerZeroSpecMap_completion
