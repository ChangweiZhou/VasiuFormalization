import RequestProject.Vasiu.OriginalAffinePairDiagonalMap
import RequestProject.Vasiu.CoefficientStageCancelBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

/-- Actual left scalar extension, followed by the originally chosen model comparison. -/
def finiteAffineStageLeftComparison
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (i : ι) :
    letI := A.hom.sectionsAlgebra (U i).1
    R ⊗[E] M.stageRing E i ≃ₐ[R] Γ(A.carrier,(U i).1) := by
  letI := A.hom.sectionsAlgebra (U i).1
  exact (Algebra.TensorProduct.cancelBaseChange R0 E R R (M.model i)).trans (M.iso i)

theorem finiteAffineStageLeftComparison_restriction
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (F : A.FiniteAffineRestrictionMapData M E)
    (a : A.AffineFamilyRestrictionIndex U)
    (z : R ⊗[E] M.stageRing E a.1.1) :
    A.finiteAffineStageLeftComparison M E a.1.2
      (Algebra.TensorProduct.map (AlgHom.id R R) (F.stageRestriction a) z) =
      (A.carrier.presheaf.map (homOfLE a.2).op)
        (A.finiteAffineStageLeftComparison M E a.1.1 z) := by
  letI := A.hom.sectionsAlgebra (U a.1.1).1
  letI := A.hom.sectionsAlgebra (U a.1.2).1
  have hh := coefficientStage_cancelBaseChange_intertwines E (F.map a)
    (A.finiteAffineModelRestriction M a) (F.ambient a)
  have ht := congrArg (M.iso a.1.2) (DFunLike.congr_fun hh z)
  exact ht.trans (A.finiteAffineModelRestriction_readback M a
    (Algebra.TensorProduct.cancelBaseChange R0 E R R (M.model a.1.1) z))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineStageLeftComparison
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineStageLeftComparison_restriction
