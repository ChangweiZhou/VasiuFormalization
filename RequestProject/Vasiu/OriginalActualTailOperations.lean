import RequestProject.Vasiu.OriginalActualTailIdentitySourceProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ONE actual finite coefficient stage carries the original section,
inverse and multiplication with literal original readbacks. No stage group
laws, properness or connectedness are assumed or asserted. -/
/- Actual original-tail construction: original actual-tail operations, no group laws assumed. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
local instance originalActualTailOperationsFullAlgebra :
    Algebra (actualStageRing O0 b) (originalPrescribedDrinfeldLimitRing O0) :=
  actualStageFullAlgebra O0 b
variable
  (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing O0))))
  {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)

structure OriginalActualTailOperationData (j : (Under b)ᵒᵖ) where
  one : (actualTailSpecDiagram O0 b).obj j ⟶ actualTailBaseChangeObj p0 j
  inv : actualTailBaseChangeObj p0 j ⟶ actualTailBaseChangeObj p0 j
  mul : pullback
      (pullback.snd p0 ((actualTailSpecStructure O0 b).app j))
      (pullback.snd p0 ((actualTailSpecStructure O0 b).app j)) ⟶
    actualTailBaseChangeObj p0 j
  one_hom : one ≫ pullback.snd _ _ = 𝟙 _
  inv_hom : inv ≫ pullback.snd _ _ = pullback.snd _ _
  mul_hom : mul ≫ pullback.snd _ _ = pullback.fst _ _ ≫ pullback.snd _ _
  one_readback : (actualTailSpecCone O0 b).π.app j ≫ one ≫ pullback.fst _ _ =
    A.one ≫ e.inv ≫ pullback.fst _ _
  inv_readback : actualTailBaseChangeProjection p0 j ≫ inv ≫ pullback.fst _ _ =
    e.hom ≫ A.inv ≫ e.inv ≫ pullback.fst _ _
  mul_readback :
    actualTailBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j ≫
      (relativeProductBaseChangeIso p0 ((actualTailSpecStructure O0 b).app j)).hom ≫
        mul ≫ pullback.fst _ _ =
    (originalProductBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) A.hom e he).hom ≫
      A.mul ≫ e.inv ≫ pullback.fst _ _

theorem exists_original_common_actualTail_operations
    [QuasiCompact p0] [QuasiSeparated p0] [LocallyOfFinitePresentation p0] :
    ∃ j : (Under b)ᵒᵖ,
      Nonempty (A.OriginalActualTailOperationData p0 e he j) := by
  obtain ⟨j,aE,hread,haE⟩ := A.operations_descend_to_common_actualTail_stage p0 e he
  obtain ⟨oneE,invE,mulE,h1,hi,hm,h1f,hif,hmf⟩ :=
    actualTail_operations_of_fixed_maps p0 j aE haE
  refine ⟨j,⟨{
    one := oneE, inv := invE, mul := mulE
    one_hom := h1, inv_hom := hi, mul_hom := hm
    one_readback := ?_, inv_readback := ?_, mul_readback := ?_ }⟩⟩
  · rw [h1f,← Category.assoc,← actualTailIdentityAmbientSection_projection]
    rw [Category.assoc,hread .one]
    simp only [originalOperationToFixedModel,actualTailIdentityAmbientSection]
    let β := Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))
    change pullback.lift β (𝟙 _) (by simp) ≫ pullback.snd (𝟙 _) β ≫
      A.one ≫ e.inv ≫ pullback.fst p0 β = A.one ≫ e.inv ≫ pullback.fst p0 β
    rw [← Category.assoc,pullback.lift_snd,Category.id_comp]
  · rw [hif]
    exact hread .inv
  · rw [hmf]
    exact hread .mul

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_original_common_actualTail_operations
