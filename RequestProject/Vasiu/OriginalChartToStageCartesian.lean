import RequestProject.Vasiu.OriginalChartToStageNaturality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual Cartesian affine-chart comparisons, and Cartesianity of EVERY
original inclusion. Both come from the constructed comparison and literal
restriction naturality, not from a local-isomorphism-only argument. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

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

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.originalChartToStage_isPullback
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.originalChartToStage_inclusion_isPullback
