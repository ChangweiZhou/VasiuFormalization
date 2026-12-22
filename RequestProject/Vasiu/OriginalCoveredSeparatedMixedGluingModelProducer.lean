import RequestProject.Vasiu.OriginalMixedGluingModelProducer
import RequestProject.Vasiu.OriginalMixedPrincipalCoverStageExtension
import RequestProject.Vasiu.OriginalAffinePairDiagonalCertificateExtension

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original-only producer retaining the actual descended principal cover,
then obtaining gluing properties without replacing chosen models or maps. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι]

def FiniteAffineFamilyHasCoveredSeparatedMixedRelOneGluingModels (U : ι → A.carrier.affineOpens) : Prop :=
  ∃ σ : ∀ i, Finset Γ(A.carrier,(U i).1),
    (∀ i, Ideal.span (σ i : Set Γ(A.carrier,(U i).1)) = ⊤) ∧
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0,
        ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
          (∀ k : ι ⊕ (Σ i, σ i), Algebra.Smooth D (D ⊗[R0] M.model k)) ∧
          (∀ j : Σ i, σ i, Algebra.IsStandardSmoothOfRelativeDimension 1 D
            (D ⊗[R0] M.model (Sum.inr j))) ∧
          ∃ F : A.FiniteAffineRestrictionFunctorData M D,
            F.HasOpenRestrictions ∧ F.HasIntersectionPushouts ∧
            A.MixedPrincipalStageCertificatesAndCover U σ M D F.toFiniteAffineRestrictionMapData ∧
            F.toFiniteAffineRestrictionMapData.HasSurjectivePairDiagonals

theorem mixedRelOne_restrictionModels_to_covered_separated_gluingModels
    (U : ι → A.carrier.affineOpens)
    (h : A.FiniteAffineFamilyHasMixedRelOneRestrictionModels U) :
    A.FiniteAffineFamilyHasCoveredSeparatedMixedRelOneGluingModels U := by
  obtain ⟨σ,hσ,R0,hR0,hN,M,D,hD,hDN,hsm,hrel,⟨F⟩⟩ := h
  letI := hN
  obtain ⟨E,hDE,hE,K,hEK,hK,hcover⟩ := A.mixedPrincipalRestrictions_common_cover_stage
    U σ M D hD F.toFiniteAffineRestrictionMapData hσ
  let F₀ := (F.extend hDE).extend hEK
  obtain ⟨K₁,hKK₁,hK₁,hdiag⟩ :=
    F₀.toFiniteAffineRestrictionMapData.exists_pairDiagonal_stage hK
  let F₁ := F₀.extend hKK₁
  obtain ⟨L,hKL,hL,T,hT,hQ,hopen,hpush⟩ := F₁.exists_common_glue_stage hK₁
  let Q := flattenCoefficientStage L T
  let hDQ : D ≤ Q := (((hDE.trans hEK).trans hKK₁).trans hKL).trans (le_flattenCoefficientStage L T)
  let G := (F₁.extend hKL).extend (le_flattenCoefficientStage L T)
  have hcoverK₁ := A.mixedPrincipalStageCertificatesAndCover_extend U σ M hKK₁
    F₀.toFiniteAffineRestrictionMapData hcover
  have hcoverL := A.mixedPrincipalStageCertificatesAndCover_extend U σ M hKL
    F₁.toFiniteAffineRestrictionMapData hcoverK₁
  have hcoverQ := A.mixedPrincipalStageCertificatesAndCover_extend U σ M
    (le_flattenCoefficientStage L T) (F₁.extend hKL).toFiniteAffineRestrictionMapData hcoverL
  have hdiagL := FiniteAffineRestrictionMapData.HasSurjectivePairDiagonals.extend
    F₁.toFiniteAffineRestrictionMapData hKL hdiag
  have hdiagQ := FiniteAffineRestrictionMapData.HasSurjectivePairDiagonals.extend
    (F₁.extend hKL).toFiniteAffineRestrictionMapData (le_flattenCoefficientStage L T) hdiagL
  refine ⟨σ,hσ,R0,hR0,hN,M,Q,hQ,isNoetherianRing_of_fg hQ,?_,?_,G,hopen,hpush,hcoverQ,hdiagQ⟩
  · intro k
    letI := hsm k
    exact smooth_coefficient_stage_mono (B := M.model k) hDQ
  · intro j
    letI := hrel j
    exact standardSmooth_relativeDimension_coefficient_stage_mono
      (B := M.model (Sum.inr j)) 1 hDQ

theorem exists_tripleRefinedAtlas_covered_separated_mixed_gluing_models
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧
      ∃ P : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2),
        A.FiniteAffineFamilyHasCoveredSeparatedMixedRelOneGluingModels
          (A.tripleRefinedAtlasFamily U P) := by
  obtain ⟨s,U,hcover,P,hm⟩ := A.exists_tripleRefinedAtlas_mixed_restriction_models
  exact ⟨s,U,hcover,P,A.mixedRelOne_restrictionModels_to_covered_separated_gluingModels _ hm⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedRelOne_restrictionModels_to_covered_separated_gluingModels
#print axioms VasiuICM.AbelianSchemeCore.exists_tripleRefinedAtlas_covered_separated_mixed_gluing_models
