import RequestProject.Vasiu.OriginalStageChartPullbackIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The genuine original-to-stage chart maps preserve every original
restriction and the structural base map. These are actual gluing inputs. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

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

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.originalChartToStage_naturality
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.originalChartToStage_structure
