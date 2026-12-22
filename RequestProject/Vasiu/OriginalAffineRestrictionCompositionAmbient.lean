import RequestProject.Vasiu.OriginalAffineRestrictionMapData
import RequestProject.Vasiu.OriginalAffineModelRestrictionFunctoriality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding the restriction maps of the affine family is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} (M : A.FiniteAffineFamilyPolynomialModelData U R0)

theorem finiteAffineRestriction_composition_ambient
    {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionMapData M D)
    (i j k : ι) (hji : (U j).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1)
    (x : D ⊗[R0] M.model i) :
    tensorCoefficientMap D (F.map ⟨(j,k),hkj⟩ (F.map ⟨(i,j),hji⟩ x)) =
      tensorCoefficientMap D (F.map ⟨(i,k),hkj.trans hji⟩ x) := by
  rw [F.ambient ⟨(j,k),hkj⟩,F.ambient ⟨(i,j),hji⟩,
    F.ambient ⟨(i,k),hkj.trans hji⟩]
  exact DFunLike.congr_fun (A.finiteAffineModelRestriction_comp M i j k hji hkj)
    (tensorCoefficientMap D x)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineRestriction_composition_ambient
