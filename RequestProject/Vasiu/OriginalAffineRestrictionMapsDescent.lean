import RequestProject.Vasiu.OriginalAffineRestrictionMapData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! All actual restrictions descend to ONE coefficient stage, with literal
original comparison maps retained by FiniteAffineRestrictionMapData.readback. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens) (R0 : Subalgebra ℤ R)

theorem finite_affine_restriction_maps_descend
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D0 : Subalgebra R0 R) (hD0 : D0.FG) :
    ∃ D : Subalgebra R0 R, D0 ≤ D ∧ D.FG ∧
      Nonempty (A.FiniteAffineRestrictionMapData M D) := by
  classical
  letI : Fintype (A.AffineFamilyRestrictionIndex U) := Fintype.ofFinite _
  obtain ⟨D,hD0D,hD,f,hf⟩ := finite_family_scalar_maps_coefficients_descend
    (fun a : A.AffineFamilyRestrictionIndex U => M.n a.1.1)
    (fun a => M.m a.1.1) (fun a => M.p a.1.1)
    (fun a => M.model a.1.2) D0 hD0 (A.finiteAffineModelRestriction M)
  refine ⟨D,hD0D,hD,⟨⟨f,?_⟩⟩⟩
  intro a z
  exact DFunLike.congr_fun (hf a) z

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finite_affine_restriction_maps_descend
