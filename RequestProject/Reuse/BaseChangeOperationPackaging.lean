import RequestProject.Vasiu.OriginalOperationsCommonCoefficientStage

/-! Fixed-model maps on a single genuine base change package into operations.
No group laws or descent hypotheses are hidden in this geometric construction. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open AbelianSchemeCore
variable {D : Type} [CommRing D]
  {X0 T : Scheme} (p0 : X0 ⟶ Spec (.of D)) (β : T ⟶ Spec (.of D))

def baseChangeIdentitySourceSection :
    T ⟶
      pullback (originalOperationStructure p0 .one) β :=
  pullback.lift β (𝟙 _) (by simp [originalOperationStructure])

theorem baseChange_operations_of_fixed_maps
   
    (aE : ∀ i, pullback (originalOperationStructure p0 i) β ⟶ X0)
    (haE : ∀ i, aE i ≫ p0 = pullback.fst _ _ ≫ originalOperationStructure p0 i) :
    ∃ oneE : T ⟶ pullback p0 β,
    ∃ invE : pullback p0 β ⟶ pullback p0 β,
    ∃ mulE : pullback
        (pullback.snd p0 β)
        (pullback.snd p0 β) ⟶
      pullback p0 β,
      oneE ≫ pullback.snd _ _ = 𝟙 _ ∧
      invE ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      mulE ≫ pullback.snd _ _ = pullback.fst _ _ ≫ pullback.snd _ _ ∧
      oneE ≫ pullback.fst _ _ = baseChangeIdentitySourceSection p0 β ≫ aE .one ∧
      invE ≫ pullback.fst _ _ = aE .inv ∧
      (relativeProductBaseChangeIso p0 β).hom ≫
        mulE ≫ pullback.fst _ _ = aE .mul := by
  let p2 := pullback.fst p0 p0 ≫ p0
  have h1 : (baseChangeIdentitySourceSection p0 β ≫ aE .one) ≫ p0 = (𝟙 _) ≫ β := by
    rw [Category.assoc,haE .one]
    simp [baseChangeIdentitySourceSection,originalOperationStructure,Category.assoc]
  let oneE := pullback.lift (baseChangeIdentitySourceSection p0 β ≫ aE .one) (𝟙 _) h1
  have hi : aE .inv ≫ p0 = pullback.snd p0 β ≫ β :=
    (haE .inv).trans pullback.condition
  let invE := pullback.lift (aE .inv) (pullback.snd p0 β) hi
  have hm : aE .mul ≫ p0 = pullback.snd p2 β ≫ β :=
    (haE .mul).trans pullback.condition
  let mlift := pullback.lift (aE .mul) (pullback.snd p2 β) hm
  let ep := relativeProductBaseChangeIso p0 β
  let mulE := ep.inv ≫ mlift
  refine ⟨oneE,invE,mulE,pullback.lift_snd ..,pullback.lift_snd ..,?_,
    pullback.lift_fst ..,pullback.lift_fst ..,?_⟩
  · change ep.inv ≫ mlift ≫ pullback.snd p0 β = _
    rw [show mlift ≫ pullback.snd p0 β = pullback.snd p2 β from pullback.lift_snd ..]
    apply (cancel_epi ep.hom).mp
    simp only [← Category.assoc,ep.hom_inv_id,Category.id_comp]
    simpa only [Category.assoc] using! (relativeProductBaseChangeIso_hom_fst_snd p0 β).symm
  · change ep.hom ≫ (ep.inv ≫ mlift) ≫ pullback.fst p0 β = _
    simp only [← Category.assoc,ep.hom_inv_id,Category.id_comp]
    exact pullback.lift_fst ..

end VasiuICM
#print axioms VasiuICM.baseChange_operations_of_fixed_maps
