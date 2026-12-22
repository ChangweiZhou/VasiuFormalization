import RequestProject.Vasiu.OriginalAffineStageRightComparison
import RequestProject.Vasiu.OriginalAffineStageRing

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

namespace FiniteAffineRestrictionMapData
variable {A} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {E : Subalgebra R0 R}

def stageRestriction (F : A.FiniteAffineRestrictionMapData M E)
    (a : A.AffineFamilyRestrictionIndex U) :
    M.stageRing E a.1.1 →ₐ[E] M.stageRing E a.1.2 := F.map a

def stageRightRestriction (F : A.FiniteAffineRestrictionMapData M E)
    (a : A.AffineFamilyRestrictionIndex U) :
    (M.stageRing E a.1.1) ⊗[E] R →+* (M.stageRing E a.1.2) ⊗[E] R :=
  (Algebra.TensorProduct.map (F.stageRestriction a) (AlgHom.id E R)).toRingHom

end FiniteAffineRestrictionMapData

theorem finiteAffineStageRightComparison_apply
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (i : ι) (z : (M.stageRing E i) ⊗[E] R) :
    A.finiteAffineStageRightComparison M E i z =
      M.iso i (coefficientStageRightCancelEquiv (B := M.model i) E z) := rfl


theorem finiteAffineStageRightRestriction_ambient
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (F : A.FiniteAffineRestrictionMapData M E)
    (a : A.AffineFamilyRestrictionIndex U)
    (z : (M.stageRing E a.1.1) ⊗[E] R) :
    M.iso a.1.2 (coefficientStageRightCancelEquiv (B := M.model a.1.2) E
      (F.stageRightRestriction a z)) =
      (A.carrier.presheaf.map (homOfLE a.2).op)
        (M.iso a.1.1 (coefficientStageRightCancelEquiv (B := M.model a.1.1) E z)) := by
  letI := A.hom.sectionsAlgebra (U a.1.1).1
  letI := A.hom.sectionsAlgebra (U a.1.2).1
  have hh := coefficientStageRightCancelEquiv_intertwines E (F.map a)
    (A.finiteAffineModelRestriction M a) (F.ambient a) z
  have hh' := congrArg (M.iso a.1.2) hh
  exact hh'.trans (A.finiteAffineModelRestriction_readback M a
    (coefficientStageRightCancelEquiv (B := M.model a.1.1) E z))

 theorem finiteAffineStageRightComparison_restriction
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (F : A.FiniteAffineRestrictionMapData M E)
    (a : A.AffineFamilyRestrictionIndex U)
    (z : (M.stageRing E a.1.1) ⊗[E] R) :
    A.finiteAffineStageRightComparison M E a.1.2
      (F.stageRightRestriction a z) =
      (A.carrier.presheaf.map (homOfLE a.2).op)
        (A.finiteAffineStageRightComparison M E a.1.1 z) := by
  rw [A.finiteAffineStageRightComparison_apply,
    A.finiteAffineStageRightComparison_apply]
  exact A.finiteAffineStageRightRestriction_ambient M E F a z

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineStageRightComparison_restriction

#print axioms VasiuICM.AbelianSchemeCore.finiteAffineStageRightComparison_apply

#print axioms VasiuICM.AbelianSchemeCore.finiteAffineStageRightRestriction_ambient
