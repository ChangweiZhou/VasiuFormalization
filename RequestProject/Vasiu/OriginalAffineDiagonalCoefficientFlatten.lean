import RequestProject.Vasiu.OriginalAffineDiagonalCoefficientMap
import RequestProject.Vasiu.OriginalAffineDiagonalFlatNamedOutput
import RequestProject.Vasiu.CoefficientStageDiagonalScalarSurjectiveFlatten

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {E : Subalgebra R0 R}

theorem pairDiagonalCoefficientSurjective_flatten
    (F : A.FiniteAffineRestrictionMapData M E) (T : Subalgebra E R)
    (i j k : ι) (hk : (U k).1 = (U i).1 ⊓ (U j).1)
    (h : Function.Surjective (F.stagePairDiagonalCoefficientMap T i j k hk)) :
    (F.extend (le_flattenCoefficientStage E T)).PairDiagonalSurjective i j k hk := by
  have ho := coefficientStage_scalarDiagonal_surjective_flatten E T
    (F.map ⟨(i,k),hk.le.trans inf_le_left⟩)
    (F.map ⟨(j,k),hk.le.trans inf_le_right⟩) h
  exact F.pairDiagonal_flatNamed_output T i j k hk ho

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.pairDiagonalCoefficientSurjective_flatten
