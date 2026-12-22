import RequestProject.Vasiu.OriginalAffineRestrictionMapData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Named native tensor instances isolate the actual dependent polynomial
models from repeated recursive instance synthesis. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

instance stageModel_commRing (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (i : ι) : CommRing (E ⊗[R0] M.model i) :=
  Algebra.TensorProduct.instCommRing (R := R0) (A := E) (B := M.model i)

instance stageModel_algebra (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (i : ι) : Algebra E (E ⊗[R0] M.model i) :=
  Algebra.TensorProduct.leftAlgebra (R := R0) (S := E) (A := E) (B := M.model i)

instance stageRightModel_commRing (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (i : ι) : CommRing ((E ⊗[R0] M.model i) ⊗[E] R) :=
  Algebra.TensorProduct.instCommRing (R := E) (A := E ⊗[R0] M.model i) (B := R)

end VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData.stageModel_commRing
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData.stageModel_algebra
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineFamilyPolynomialModelData.stageRightModel_commRing
