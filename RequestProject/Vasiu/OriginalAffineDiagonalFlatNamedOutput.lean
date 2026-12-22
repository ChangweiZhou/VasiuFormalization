import RequestProject.Vasiu.OriginalAffinePairDiagonalSurjectivityPredicate
import RequestProject.Vasiu.OriginalAffineStageLeftScalarDiagonal
import RequestProject.Vasiu.CoefficientStageLeftFlattenTensorLiftSurjectiveNamed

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

theorem pairDiagonal_flatNamed_output
    (F : A.FiniteAffineRestrictionMapData M E) (T : Subalgebra E R)
    (i j k : ι) (hk : (U k).1 = (U i).1 ⊓ (U j).1)
    (h : Function.Surjective (Algebra.TensorProduct.lift
      (coefficientStageFlatNamedMap E T (F.map ⟨(i,k),hk.le.trans inf_le_left⟩))
      (coefficientStageFlatNamedMap E T (F.map ⟨(j,k),hk.le.trans inf_le_right⟩))
      (fun _ _ => Commute.all _ _))) :
    (F.extend (le_flattenCoefficientStage E T)).PairDiagonalSurjective i j k hk := by
  exact h

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.pairDiagonal_flatNamed_output
