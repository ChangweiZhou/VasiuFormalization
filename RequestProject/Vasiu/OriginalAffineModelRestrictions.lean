import RequestProject.Vasiu.OriginalFiniteAffineFamilySmoothModelData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual restrictions of the original family, conjugated by the SAME
chosen polynomial-model comparisons. No new model or arbitrary maps chosen. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)

abbrev AffineFamilyRestrictionIndex :=
  {ij : ι × ι // (U ij.2).1 ≤ (U ij.1).1}

variable {A U} {R0 : Subalgebra ℤ R}

def finiteAffineModelRestriction
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (a : A.AffineFamilyRestrictionIndex U) :
    R ⊗[R0] M.model a.1.1 →ₐ[R] R ⊗[R0] M.model a.1.2 := by
  letI := A.hom.sectionsAlgebra (U a.1.1).1
  letI := A.hom.sectionsAlgebra (U a.1.2).1
  exact (M.iso a.1.2).symm.toAlgHom.comp
    ((A.affineAtlasRestriction (U a.1.1).1 (U a.1.2).1 a.2).comp
      (M.iso a.1.1).toAlgHom)

theorem finiteAffineModelRestriction_readback
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (a : A.AffineFamilyRestrictionIndex U) (z : R ⊗[R0] M.model a.1.1) :
    M.iso a.1.2 (A.finiteAffineModelRestriction M a z) =
      (A.carrier.presheaf.map (homOfLE a.2).op).hom (M.iso a.1.1 z) := by
  letI := A.hom.sectionsAlgebra (U a.1.1).1
  letI := A.hom.sectionsAlgebra (U a.1.2).1
  change (M.iso a.1.2) ((M.iso a.1.2).symm
    ((A.carrier.presheaf.map (homOfLE a.2).op).hom (M.iso a.1.1 z))) = _
  exact (M.iso a.1.2).apply_symm_apply _

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineModelRestriction_readback
