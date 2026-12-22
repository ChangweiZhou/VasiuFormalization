import RequestProject.Vasiu.OriginalAffineModelRestrictions
import RequestProject.Vasiu.FiniteFamilyScalarMapCoefficientDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

/-- Actual chosen restriction maps and their literal ambient comparison.
The pointwise field avoids repeatedly synthesizing tensor scalar towers in a
large dependent existential; it is equality of the same actual maps. -/
structure FiniteAffineRestrictionMapData
    (M : A.FiniteAffineFamilyPolynomialModelData U R0) (D : Subalgebra R0 R) where
  map : ∀ a : A.AffineFamilyRestrictionIndex U,
    D ⊗[R0] M.model a.1.1 →ₐ[D] D ⊗[R0] M.model a.1.2
  ambient : ∀ a z, tensorCoefficientMap D (map a z) =
    A.finiteAffineModelRestriction M a (tensorCoefficientMap D z)

namespace FiniteAffineRestrictionMapData
variable {A} {M : A.FiniteAffineFamilyPolynomialModelData U R0} {D : Subalgebra R0 R}

theorem readback (F : A.FiniteAffineRestrictionMapData M D)
    (a : A.AffineFamilyRestrictionIndex U) (z : D ⊗[R0] M.model a.1.1) :
    M.iso a.1.2 (tensorCoefficientMap D (F.map a z)) =
      (A.carrier.presheaf.map (homOfLE a.2).op).hom
        (M.iso a.1.1 (tensorCoefficientMap D z)) := by
  rw [F.ambient]
  exact A.finiteAffineModelRestriction_readback M a _

end FiniteAffineRestrictionMapData
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionMapData.readback
