import RequestProject.Vasiu.OriginalAffineStageLeftComparison
import RequestProject.Vasiu.OriginalAffinePairDiagonalSurjective
import RequestProject.Vasiu.TensorLiftSurjectiveConjugation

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

/-- The SAME stage diagonal algebra map becomes surjective over the original base,
by actual original separatedness and the specified model comparisons. -/
theorem finiteAffineStageDiagonal_ambient_surjective
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (F : A.FiniteAffineRestrictionMapData M E)
    (i j k : ι) (hk : (U k).1 = (U i).1 ⊓ (U j).1) :
    Function.Surjective (Algebra.TensorProduct.map (AlgHom.id R R)
      (F.stagePairDiagonal i j k (hk.le.trans inf_le_left) (hk.le.trans inf_le_right))) := by
  letI := A.hom.sectionsAlgebra (U i).1
  letI := A.hom.sectionsAlgebra (U j).1
  letI := A.hom.sectionsAlgebra (U k).1
  apply tensorLift_leftCoefficient_surjective
  apply tensorLift_surjective_conjugation _ _
    (A.affineAtlasRestriction (U i).1 (U k).1 (hk.le.trans inf_le_left))
    (A.affineAtlasRestriction (U j).1 (U k).1 (hk.le.trans inf_le_right))
    (A.finiteAffineStageLeftComparison M E i)
    (A.finiteAffineStageLeftComparison M E j)
    (A.finiteAffineStageLeftComparison M E k)
  · intro z
    exact A.finiteAffineStageLeftComparison_restriction M E F
      ⟨(i,k),hk.le.trans inf_le_left⟩ z
  · intro z
    exact A.finiteAffineStageLeftComparison_restriction M E F
      ⟨(j,k),hk.le.trans inf_le_right⟩ z
  · exact A.affineAtlasPairDiagonalMap_surjective (U i) (U j) (U k) hk

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineStageDiagonal_ambient_surjective
