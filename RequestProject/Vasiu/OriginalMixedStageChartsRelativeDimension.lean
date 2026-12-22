import RequestProject.Vasiu.OriginalMixedPrincipalCommonCoverStage
import RequestProject.Vasiu.PrincipalMapCertificatesRelativeDimension

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME principal pieces and their proved stage cover give relative
 dimension one for each literal original-label stage chart. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (σ : ∀ i, Finset Γ(A.carrier,(U i).1)) {R0 : Subalgebra ℤ R}

theorem mixedStageCharts_smooth_relativeDimension
    (n : ℕ)
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (K : Subalgebra R0 R) (G : A.FiniteAffineRestrictionMapData M K)
    (hc : A.MixedPrincipalStageCertificatesAndCover U σ M K G)
    (hrel : ∀ j : Σ i, σ i,
      Algebra.IsStandardSmoothOfRelativeDimension n K (M.stageRing K (Sum.inr j)))
    (i : ι) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (M.stageRing K (Sum.inl i))))) := by
  obtain ⟨b,_,hspan,hcert,_⟩ := hc
  exact principalMapCertificates_smooth_relativeDimension n
    (fun t : σ i => M.stageRing K (Sum.inr ⟨i,t⟩))
    (fun t => G.stageRestriction (A.mixedPrincipalRestrictionIndex U σ ⟨i,t⟩))
    (b i) (hspan i) (fun t => hcert ⟨i,t⟩) (fun t => hrel ⟨i,t⟩)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedStageCharts_smooth_relativeDimension
