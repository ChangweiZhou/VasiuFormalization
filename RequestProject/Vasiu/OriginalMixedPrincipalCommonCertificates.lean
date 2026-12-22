import RequestProject.Vasiu.OriginalMixedPrincipalCertificateStage
import RequestProject.Vasiu.FiniteFamilyPrincipalCertificatesCommonStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual distinguished principal pieces acquire exact localization
certificates at ONE stage, retaining every originally shared denominator. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (σ : ∀ i, Finset Γ(A.carrier,(U i).1)) {R0 : Subalgebra ℤ R}

theorem mixedPrincipalRestrictions_common_certificates
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (E : Subalgebra R0 R) (hE : E.FG) (F : A.FiniteAffineRestrictionMapData M E)
    (b : ∀ i, σ i → M.stageRing E (Sum.inl i))
    (hb : ∀ i j, M.iso (Sum.inl i) (tensorCoefficientMap E (b i j)) = j.1) :
    ∃ (K : Subalgebra R0 R) (hEK : E ≤ K), K.FG ∧
      ∀ j : Σ i, σ i, PrincipalMapCertificate
        ((F.extend hEK).stageRestriction (A.mixedPrincipalRestrictionIndex U σ j)).toRingHom
        (coefficientStageMap hEK (b j.1 j.2)) := by
  classical
  have hj (j : Σ i, σ i) := A.mixedPrincipalRestriction_eventually_certificate
    U σ M E hE F j (b j.1 j.2) (hb j.1 j.2)
  exact finite_family_principalCertificates_common_stage
    (fun j : Σ i, σ i => M.model (Sum.inl j.1))
    (fun j : Σ i, σ i => M.model (Sum.inr j)) E hE
    (fun j => F.stageRestriction (A.mixedPrincipalRestrictionIndex U σ j))
    (fun j => b j.1 j.2) hj

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedPrincipalRestrictions_common_certificates
