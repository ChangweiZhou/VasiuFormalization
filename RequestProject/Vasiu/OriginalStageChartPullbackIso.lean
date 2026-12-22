import RequestProject.Vasiu.OriginalStageChartCoefficientComparison
import RequestProject.Vasiu.OriginalAffineDifferentialCoordinate

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An ACTUAL stage affine chart pulls back to the original open subscheme.
Both projection readbacks retain the chosen coefficient map and original
structural morphism; no affine comparison is a hypothesis. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def originalChartToStage (i : ι) : (U i).1.toScheme ⟶ F.stageSpec i :=
  (U i).2.isoSpec.hom ≫ Spec.map (F.stageOriginalCoefficientMap i)

def stageChartPullbackIso (i : ι) :
    pullback (F.stageSpecStructure i) (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅
      (U i).1.toScheme :=
  pullbackSpecIso D (M.stageRing D i) R ≪≫
    (Scheme.Spec.mapIso (F.stageOriginalTensorIso i).op).symm ≪≫ (U i).2.isoSpec.symm

theorem stageChartPullbackIso_inv_fst (i : ι) :
    (F.stageChartPullbackIso i).inv ≫ pullback.fst _ _ = F.originalChartToStage i := by
  simp only [stageChartPullbackIso,stageSpecStructure,Iso.trans_inv,Iso.symm_inv,Category.assoc,
    pullbackSpecIso_inv_fst]
  change (U i).2.isoSpec.hom ≫ Spec.map (F.stageOriginalTensorIso i).hom ≫
    Spec.map (tensorCoefficientLeft D R (M.stageRing D i)) = _
  rw [← Spec.map_comp,F.stageOriginalTensorIso_left]
  rfl

theorem stageChartPullbackIso_inv_snd (i : ι) :
    (F.stageChartPullbackIso i).inv ≫ pullback.snd _ _ = (U i).1.ι ≫ A.hom := by
  letI := A.hom.sectionsAlgebra (U i).1
  simp only [stageChartPullbackIso,stageSpecStructure,Iso.trans_inv,Iso.symm_inv,Category.assoc,
    pullbackSpecIso_inv_snd]
  change (U i).2.isoSpec.hom ≫ Spec.map (F.stageOriginalTensorIso i).hom ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : R →ₐ[D] (M.stageRing D i) ⊗[D] R).toRingHom) = _
  rw [← Spec.map_comp,F.stageOriginalTensorIso_right,
    originalAffine_structural_eq A.hom (U i).1 (U i).2]
  simp only [IsAffineOpen.fromSpec,← Category.assoc,Iso.hom_inv_id,Category.id_comp]

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageChartPullbackIso
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageChartPullbackIso_inv_fst
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageChartPullbackIso_inv_snd
