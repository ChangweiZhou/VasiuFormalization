import RequestProject.Vasiu.OriginalFiniteAffineFamilySmoothModelData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal ambient comparison for the actual enlarged chart models.
It records canonical tensor reassociation explicitly, without a new gluing or
cartesian-square assertion. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
  {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

/-- Canonical comparison for the SAME scalar-extended model at a new stage. -/
def stageComparison (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (i : ι) :
    letI := A.hom.sectionsAlgebra (U i).1
    R ⊗[D] (D ⊗[R0] M.model i) ≃ₐ[R] Γ(A.carrier,(U i).1) := by
  letI := A.hom.sectionsAlgebra (U i).1
  exact (Algebra.TensorProduct.cancelBaseChange R0 D R R (M.model i)).trans (M.iso i)

theorem stageComparison_tmul
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (i : ι) (r : R) (d : D) (b : M.model i) :
    M.stageComparison D i (r ⊗ₜ[D] (d ⊗ₜ[R0] b)) =
      M.iso i (((d : R) * r) ⊗ₜ[R0] b) := by
  dsimp only [stageComparison, AlgEquiv.trans_apply]
  rw [Algebra.TensorProduct.cancelBaseChange_tmul]
  rfl

theorem stageComparison_one_tmul
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (i : ι) (b : M.model i) :
    M.stageComparison D i (1 ⊗ₜ[D] (1 ⊗ₜ[R0] b)) =
      M.iso i (1 ⊗ₜ[R0] b) := by
  rw [stageComparison_tmul]
  change M.iso i (((1 : R) * 1) ⊗ₜ[R0] b) = _
  rw [one_mul]

end VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData.stageComparison
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData.stageComparison_tmul
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData.stageComparison_one_tmul
