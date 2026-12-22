import RequestProject.Vasiu.OriginalAffineStageRightRestriction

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

def stageScalarRestriction (F : A.FiniteAffineRestrictionMapData M E)
    (T : Type u) [CommRing T] [Algebra E T]
    (a : A.AffineFamilyRestrictionIndex U) :
    (M.stageRing E a.1.1) ⊗[E] T →+* (M.stageRing E a.1.2) ⊗[E] T :=
  (Algebra.TensorProduct.map (F.stageRestriction a) (AlgHom.id E T)).toRingHom

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.stageScalarRestriction
