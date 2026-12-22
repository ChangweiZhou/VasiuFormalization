import RequestProject.Vasiu.OriginalAffineRestrictionMapData
import RequestProject.Vasiu.CoefficientStageAmbientSquare

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D E : Subalgebra R0 R}

/-- Extend exactly the already chosen original restriction maps; their
literal original ambient comparisons are retained. -/
def extend (F : A.FiniteAffineRestrictionMapData M D) (hDE : D ≤ E) :
    A.FiniteAffineRestrictionMapData M E where
  map a := coefficientStageScalarMapExtension hDE (F.map a)
  ambient a z := by
    have hh := coefficientStageScalarMapExtension_ambient_square hDE (F.map a)
      (A.finiteAffineModelRestriction M a) (AlgHom.ext (F.ambient a))
    exact DFunLike.congr_fun hh z

@[simp]
theorem extend_map (F : A.FiniteAffineRestrictionMapData M D) (hDE : D ≤ E)
    (a : A.AffineFamilyRestrictionIndex U) :
    (F.extend hDE).map a = coefficientStageScalarMapExtension hDE (F.map a) := rfl

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.extend
