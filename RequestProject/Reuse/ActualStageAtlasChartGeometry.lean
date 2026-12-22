import RequestProject.Reuse.ActualStageAtlasRingDiagram
import RequestProject.Vasiu.OriginalAffineDifferentialCoordinate
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! Actual chart Cartesian squares and faithfully flat reflection of original
open restrictions. No stage openness or Cartesian premise is assumed. -/
set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas.RingDiagram

/- Adapted body: RequestProject/Vasiu/OriginalStageChartPullbackIso.lean; only ring-diagram context generalized. -/
section
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {D : Type u} [CommRing D] [Algebra D R]
  {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)]
  (F : RingDiagram A U D B)

def originalChartToStage (i : ι) : (U i).1.toScheme ⟶ F.stageSpec i :=
  (U i).2.isoSpec.hom ≫ Spec.map (F.stageOriginalCoefficientMap i)

def stageChartPullbackIso (i : ι) :
    pullback (F.stageSpecStructure i) (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅
      (U i).1.toScheme :=
  pullbackSpecIso D (B i) R ≪≫
    (Scheme.Spec.mapIso (F.stageOriginalTensorIso i).op).symm ≪≫ (U i).2.isoSpec.symm

theorem stageChartPullbackIso_inv_fst (i : ι) :
    (F.stageChartPullbackIso i).inv ≫ pullback.fst _ _ = F.originalChartToStage i := by
  simp only [stageChartPullbackIso,stageSpecStructure,Iso.trans_inv,Iso.symm_inv,Category.assoc,
    pullbackSpecIso_inv_fst]
  change (U i).2.isoSpec.hom ≫ Spec.map (F.stageOriginalTensorIso i).hom ≫
    Spec.map (tensorCoefficientLeft D R (B i)) = _
  rw [← Spec.map_comp,F.stageOriginalTensorIso_left]
  rfl

theorem stageChartPullbackIso_inv_snd (i : ι) :
    (F.stageChartPullbackIso i).inv ≫ pullback.snd _ _ = (U i).1.ι ≫ A.hom := by
  letI := A.hom.sectionsAlgebra (U i).1
  simp only [stageChartPullbackIso,stageSpecStructure,Iso.trans_inv,Iso.symm_inv,Category.assoc,
    pullbackSpecIso_inv_snd]
  change (U i).2.isoSpec.hom ≫ Spec.map (F.stageOriginalTensorIso i).hom ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : R →ₐ[D] (B i) ⊗[D] R).toRingHom) = _
  rw [← Spec.map_comp,F.stageOriginalTensorIso_right,
    originalAffine_structural_eq A.hom (U i).1 (U i).2]
  simp only [IsAffineOpen.fromSpec,← Category.assoc,Iso.hom_inv_id,Category.id_comp]

end

/- Adapted body: RequestProject/Vasiu/OriginalChartToStageNaturality.lean; only ring-diagram context generalized. -/
section
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {D : Type u} [CommRing D] [Algebra D R]
  {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)]
  (F : RingDiagram A U D B)

theorem originalChartToStage_naturality (i j : ι) (hji : (U j).1 ≤ (U i).1) :
    F.originalChartToStage j ≫ F.stageSpecRestriction i j hji =
      A.carrier.homOfLE hji ≫ F.originalChartToStage i := by
  unfold originalChartToStage stageSpecRestriction
  rw [Category.assoc,← Spec.map_comp,F.stageOriginalCoefficientMap_naturality,
    Spec.map_comp]
  change (U j).1.toSpecΓ ≫ Spec.map (A.carrier.presheaf.map (homOfLE hji).op) ≫
    Spec.map (F.stageOriginalCoefficientMap i) =
      A.carrier.homOfLE hji ≫ (U i).1.toSpecΓ ≫ Spec.map (F.stageOriginalCoefficientMap i)
  rw [← Category.assoc,Scheme.Opens.toSpecΓ_SpecMap_presheaf_map,Category.assoc]

theorem originalChartToStage_structure (i : ι) :
    F.originalChartToStage i ≫ F.stageSpecStructure i =
      (U i).1.ι ≫ A.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap D R)) := by
  rw [← F.stageChartPullbackIso_inv_fst]
  rw [Category.assoc,pullback.condition,← Category.assoc,F.stageChartPullbackIso_inv_snd,
    Category.assoc]

end

/- Adapted body: RequestProject/Vasiu/OriginalChartToStageCartesian.lean; only ring-diagram context generalized. -/
section
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {D : Type u} [CommRing D] [Algebra D R]
  {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)]
  (F : RingDiagram A U D B)

theorem originalChartToStage_isPullback (i : ι) :
    IsPullback (F.originalChartToStage i) ((U i).1.ι ≫ A.hom)
      (F.stageSpecStructure i) (Spec.map (CommRingCat.ofHom (algebraMap D R))) :=
  IsPullback.of_iso_pullback
    ⟨by simpa only [Category.assoc] using! F.originalChartToStage_structure i⟩
    (F.stageChartPullbackIso i).symm
    (F.stageChartPullbackIso_inv_fst i) (F.stageChartPullbackIso_inv_snd i)

theorem originalChartToStage_inclusion_isPullback
    (i j : ι) (hji : (U j).1 ≤ (U i).1) :
    IsPullback (F.originalChartToStage j) (A.carrier.homOfLE hji)
      (F.stageSpecRestriction i j hji) (F.originalChartToStage i) := by
  apply (IsPullback.paste_vert_iff (F.originalChartToStage_isPullback i)
    (F.originalChartToStage_naturality i j hji)).mp
  simpa only [← Category.assoc,Scheme.homOfLE_ι,stageSpecRestriction_structure] using!
    F.originalChartToStage_isPullback j

end


section
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {D : Type u} [CommRing D] [Algebra D R]
  {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)]
  (F : RingDiagram A U D B) [Module.FaithfullyFlat D R]

/-- Exact original chart-to-stage morphisms are fpqc, by the produced square. -/
theorem originalChartToStage_fpqc (i : ι) :
    Surjective (F.originalChartToStage i) ∧ Flat (F.originalChartToStage i) ∧
      QuasiCompact (F.originalChartToStage i) := by
  have hbase : Flat (Spec.map (CommRingCat.ofHom (algebraMap D R))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap D R))) :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap D R))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hqc : QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap D R))) := inferInstance
  exact ⟨MorphismProperty.of_isPullback (P := @Surjective)
      (F.originalChartToStage_isPullback i).flip hbase.2,
    MorphismProperty.of_isPullback (P := @Flat)
      (F.originalChartToStage_isPullback i).flip hbase.1,
    MorphismProperty.of_isPullback (P := @QuasiCompact)
      (F.originalChartToStage_isPullback i).flip hqc⟩

/-- A literal original open inclusion descends to the SAME stage restriction. -/
theorem stageSpecRestriction_isOpenImmersion (i j : ι)
    (hji : (U j).1 ≤ (U i).1) :
    IsOpenImmersion (F.stageSpecRestriction i j hji) := by
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsOpenImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (F.originalChartToStage_inclusion_isPullback i j hji).flip
    ⟨⟨(F.originalChartToStage_fpqc i).1,(F.originalChartToStage_fpqc i).2.1⟩,
      (F.originalChartToStage_fpqc i).2.2⟩ inferInstance
end

end VasiuICM.ActualStageAtlas.RingDiagram
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageChartPullbackIso
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.originalChartToStage_isPullback
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.originalChartToStage_fpqc
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageSpecRestriction_isOpenImmersion
