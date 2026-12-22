import RequestProject.Vasiu.OriginalStageIntersectionAmbientPushout
import RequestProject.Vasiu.OriginalStageSpecStructure

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! Actual coefficient maps from ONE stage chart to its original sections,
and the canonical right-tensor comparison retaining both coefficient legs. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

def stageOriginalCoefficientMap (_F : A.FiniteAffineRestrictionFunctorData M D) (i : ι) :
    CommRingCat.of (M.stageRing D i) ⟶ Γ(A.carrier,(U i).1) :=
  CommRingCat.ofHom (tensorCoefficientMap (B := M.model i) D).toRingHom ≫
    (A.finiteAffineModelRingIso M i).hom

def stageOriginalTensorIso (i : ι) :
    CommRingCat.of ((M.stageRing D i) ⊗[D] R) ≅ Γ(A.carrier,(U i).1) :=
  F.rightAmbientIso i ≪≫ A.finiteAffineModelRingIso M i

theorem stageOriginalTensorIso_left (i : ι) :
    tensorCoefficientLeft D R (M.stageRing D i) ≫ (F.stageOriginalTensorIso i).hom =
      F.stageOriginalCoefficientMap i := by
  letI := A.hom.sectionsAlgebra (U i).1
  ext z
  change (M.iso i) (coefficientStageRightCancelEquiv (B := M.model i) D (z ⊗ₜ[D] (1 : R))) =
    (M.iso i) (tensorCoefficientMap D z)
  rw [coefficientStageRightCancelEquiv_tmul,one_smul]

theorem stageOriginalTensorIso_right (i : ι) :
    letI := A.hom.sectionsAlgebra (U i).1
    CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : R →ₐ[D] (M.stageRing D i) ⊗[D] R).toRingHom ≫
      (F.stageOriginalTensorIso i).hom =
        CommRingCat.ofHom (algebraMap R Γ(A.carrier,(U i).1)) := by
  letI := A.hom.sectionsAlgebra (U i).1
  ext r
  change (M.iso i) (coefficientStageRightCancelEquiv (B := M.model i) D
    ((1 : M.stageRing D i) ⊗ₜ[D] r)) = algebraMap R Γ(A.carrier,(U i).1) r
  rw [coefficientStageRightCancelEquiv_tmul,map_one,map_smul,map_one]
  simp only [Algebra.smul_def,mul_one]

theorem stageOriginalCoefficientMap_naturality (a : A.AffineFamilyRestrictionIndex U) :
    CommRingCat.ofHom (F.stageRestriction a).toRingHom ≫ F.stageOriginalCoefficientMap a.1.2 =
      F.stageOriginalCoefficientMap a.1.1 ≫ A.carrier.presheaf.map (homOfLE a.2).op := by
  letI := A.hom.sectionsAlgebra (U a.1.1).1
  letI := A.hom.sectionsAlgebra (U a.1.2).1
  ext z
  exact F.toFiniteAffineRestrictionMapData.readback a z

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageOriginalTensorIso_right
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageOriginalCoefficientMap_naturality
