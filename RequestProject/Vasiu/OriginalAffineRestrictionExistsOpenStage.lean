import RequestProject.Vasiu.OriginalAffineRestrictionOpenStage
import RequestProject.Vasiu.AffineInclusionPrincipalCertificate

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Unconditional on cover or localization witnesses: each SAME chosen
original affine restriction acquires an actual open-immersion stage. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

theorem finiteAffineRestriction_exists_open_stage
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (hD : D.FG)
    (F : A.FiniteAffineRestrictionMapData M D)
    (a : A.AffineFamilyRestrictionIndex U) :
    A.FiniteAffineRestrictionHasOpenStage M D F a := by
  obtain ⟨P,hbasic,hcover⟩ := exists_affineInclusion_principal_certificate
    (U a.1.1) (U a.1.2) a.2
  exact A.finiteAffineRestriction_has_open_stage M D hD F a P.left hbasic hcover

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineRestriction_exists_open_stage
