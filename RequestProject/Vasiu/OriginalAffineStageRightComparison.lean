import RequestProject.Vasiu.OriginalAffineRestrictionMapExtension
import RequestProject.Vasiu.OriginalAffineStageModelInstances
import RequestProject.Vasiu.CoefficientStageRightCancel

/-! Literal right-tensor comparisons for the actual chosen affine models.
The tensor commutation and cancellation are explicit, not definitional. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

def finiteAffineStageRightComparison
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (i : ι) :
    (E ⊗[R0] M.model i) ⊗[E] R ≃+* Γ(A.carrier,(U i).1) := by
  letI := A.hom.sectionsAlgebra (U i).1
  exact (coefficientStageRightCancelEquiv (B := M.model i) E).trans
    (M.iso i).toRingEquiv

 theorem finiteAffineStageRightComparison_tmul_one
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (i : ι) (y : E ⊗[R0] M.model i) :
    A.finiteAffineStageRightComparison M E i (y ⊗ₜ[E] (1 : R)) =
      M.iso i (tensorCoefficientMap E y) := by
  change M.iso i (coefficientStageRightCancelEquiv (B := M.model i) E
    (y ⊗ₜ[E] (1 : R))) = _
  rw [coefficientStageRightCancelEquiv_tmul,one_smul]


end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineStageRightComparison_tmul_one
