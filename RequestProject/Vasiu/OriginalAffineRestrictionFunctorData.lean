import RequestProject.Vasiu.OriginalAffineRestrictionMapExtension
import RequestProject.Vasiu.CoefficientStageScalarMapCoherence

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine original restriction diagrams over a coefficient stage. These
retain the original comparisons as well as literal identity/composition laws. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

structure FiniteAffineRestrictionFunctorData
    (M : A.FiniteAffineFamilyPolynomialModelData U R0) (D : Subalgebra R0 R)
    extends A.FiniteAffineRestrictionMapData M D where
  identity : ∀ i, map ⟨(i,i),le_rfl⟩ = AlgHom.id D _
  composition : ∀ i j k (hji : (U j).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1),
    (map ⟨(j,k),hkj⟩).comp (map ⟨(i,j),hji⟩) = map ⟨(i,k),hkj.trans hji⟩

namespace FiniteAffineRestrictionFunctorData
variable {A} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D E : Subalgebra R0 R}

/-- Further enlargement preserves the SAME coherent original diagram. -/
def extend (F : A.FiniteAffineRestrictionFunctorData M D) (hDE : D ≤ E) :
    A.FiniteAffineRestrictionFunctorData M E where
  toFiniteAffineRestrictionMapData := F.toFiniteAffineRestrictionMapData.extend hDE
  identity i := by
    change coefficientStageScalarMapExtension hDE (F.map ⟨(i,i),le_rfl⟩) = _
    rw [F.identity i,coefficientStageScalarMapExtension_id]
  composition i j k hji hkj := by
    change (coefficientStageScalarMapExtension hDE (F.map ⟨(j,k),hkj⟩)).comp
      (coefficientStageScalarMapExtension hDE (F.map ⟨(i,j),hji⟩)) =
        coefficientStageScalarMapExtension hDE (F.map ⟨(i,k),hkj.trans hji⟩)
    rw [← coefficientStageScalarMapExtension_comp, F.composition i j k hji hkj]

end FiniteAffineRestrictionFunctorData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.extend
