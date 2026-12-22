import RequestProject.Vasiu.OriginalAffinePairDiagonalMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {E : Subalgebra R0 R}

/-- The literal scalar extension of the SAME pair diagonal, before tensor reassociation. -/
def stagePairDiagonalCoefficientMap (F : A.FiniteAffineRestrictionMapData M E)
    (T : Type u) [CommRing T] [Algebra E T]
    (i j k : ι) (hk : (U k).1 = (U i).1 ⊓ (U j).1) :
    T ⊗[E] (M.stageRing E i ⊗[E] M.stageRing E j) →ₐ[T]
      T ⊗[E] M.stageRing E k :=
  Algebra.TensorProduct.map (AlgHom.id T T)
    (F.stagePairDiagonal i j k (hk.le.trans inf_le_left) (hk.le.trans inf_le_right))

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.stagePairDiagonalCoefficientMap
