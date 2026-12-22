import RequestProject.Vasiu.OriginalMixedSharedCoverDenominators
import RequestProject.Vasiu.OriginalAffineRestrictionPrincipalStage
import RequestProject.Vasiu.PrincipalMapCertificateCoefficientStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (σ : ∀ i, Finset Γ(A.carrier,(U i).1)) {R0 : Subalgebra ℤ R}

theorem mixedPrincipalRestriction_eventually_certificate
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (E : Subalgebra R0 R) (hE : E.FG) (F : A.FiniteAffineRestrictionMapData M E)
    (j : Σ i, σ i) (b : M.stageRing E (Sum.inl j.1))
    (hb : M.iso (Sum.inl j.1) (tensorCoefficientMap E b) = j.2.1) :
    ∃ (K : Subalgebra R0 R) (hEK : E ≤ K), K.FG ∧
      PrincipalMapCertificate
        ((F.extend hEK).stageRestriction (A.mixedPrincipalRestrictionIndex U σ j)).toRingHom
        (coefficientStageMap hEK b) := by
  obtain ⟨T,hT,hcert⟩ := A.finiteAffineRestriction_principal_stage_of_readback M E F
    (A.mixedPrincipalRestrictionIndex U σ j) j.2.1 rfl b hb
  refine ⟨flattenCoefficientStage E T, le_flattenCoefficientStage E T,
    flattenCoefficientStage_fg E hE T hT, ?_⟩
  exact coefficientStageRightFlatten_principalCertificate E T
    (F.map (A.mixedPrincipalRestrictionIndex U σ j)) b hcert

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedPrincipalRestriction_eventually_certificate
