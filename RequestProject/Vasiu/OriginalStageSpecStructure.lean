import RequestProject.Vasiu.OriginalStageRestrictionSpec

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal structural morphisms of the chosen stage affine schemes; all
restriction maps preserve precisely this base action. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def stageSpecStructure (i : ι) : F.stageSpec i ⟶ Spec (.of D) :=
  Spec.map (CommRingCat.ofHom (algebraMap D (M.stageRing D i)))

theorem stageSpecRestriction_structure (i j : ι) (hji : (U j).1 ≤ (U i).1) :
    F.stageSpecRestriction i j hji ≫ F.stageSpecStructure i = F.stageSpecStructure j := by
  unfold stageSpecRestriction stageSpecStructure
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (F.stageRestriction ⟨(i,j),hji⟩).comp_algebraMap

theorem stageSpecEqualOpenIso_structure (i j : ι) (h : (U i).1 = (U j).1) :
    (F.stageSpecEqualOpenIso i j h).hom ≫ F.stageSpecStructure j = F.stageSpecStructure i := by
  rw [stageSpecEqualOpenIso_hom,stageSpecRestriction_structure]

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageSpecRestriction_structure
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageSpecEqualOpenIso_structure
