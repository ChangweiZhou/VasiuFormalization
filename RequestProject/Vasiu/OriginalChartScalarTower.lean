import RequestProject.Vasiu.ProjectiveChartScalarCompatibility
import RequestProject.Reuse.AnthropicKaehlerModule

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The polynomial action on a whole chart agrees with the ORIGINAL
sectionsAlgebra used to define the original differential sheaf. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.ProjectiveLine

theorem structuralSectionMap_eq_original
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (W : X.Opens) :
    structuralSectionMap K sX W = (sX.constToPresheaf.app (op W)).hom := rfl

theorem chartPolynomialScalar_original_tower
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) (hg : g ≫ p1Struct K = sX)
    (i j : Fin 2) (hij : i ≠ j) :
    letI := sX.sectionsAlgebra (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    IsScalarTower K (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) := by
  letI := sX.sectionsAlgebra (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  exact (chartPolynomialScalar_comp_C K sX g hg i j hij).symm

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.chartPolynomialScalar_original_tower
