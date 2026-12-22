import RequestProject.Vasiu.OriginalAffinePairDiagonalCertificate
import RequestProject.Vasiu.CoefficientStageTensorLiftSurjectiveMonotonicity

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {E D : Subalgebra R0 R}
namespace FiniteAffineRestrictionMapData

/-- Every already-produced diagonal certificate persists for the SAME
coherent restrictions under arbitrary coefficient enlargement. -/
theorem HasSurjectivePairDiagonals.extend
    (F : A.FiniteAffineRestrictionMapData M E) (hED : E ≤ D)
    (h : F.HasSurjectivePairDiagonals) :
    (F.extend hED).HasSurjectivePairDiagonals := by
  intro i j k hk
  exact coefficientStage_tensorLift_surjective_mono hED
    (F.stageRestriction ⟨(i,k),hk.le.trans inf_le_left⟩)
    (F.stageRestriction ⟨(j,k),hk.le.trans inf_le_right⟩) (h i j k hk)

end FiniteAffineRestrictionMapData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.HasSurjectivePairDiagonals.extend
