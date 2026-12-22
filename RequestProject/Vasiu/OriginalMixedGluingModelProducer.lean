import RequestProject.Vasiu.OriginalTripleRefinedRestrictionModels
import RequestProject.Vasiu.OriginalRestrictionCommonGlueStage
import RequestProject.Vasiu.OriginalMixedTripleRefinedStageGlueData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine original-family coefficient data supporting native gluing.
The SAME mixed models retain smoothness and distinguished relative-one
pieces while all restriction maps and intersection squares acquire their
required properties at ONE final stage. Descent of the distinguished-piece
cover and identification of the base-changed glued scheme remain separate. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι]

def FiniteAffineFamilyHasMixedRelOneGluingModels (U : ι → A.carrier.affineOpens) : Prop :=
  ∃ σ : ∀ i, Finset Γ(A.carrier,(U i).1),
    (∀ i, Ideal.span (σ i : Set Γ(A.carrier,(U i).1)) = ⊤) ∧
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0,
        ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
          (∀ k : ι ⊕ (Σ i, σ i), Algebra.Smooth D (D ⊗[R0] M.model k)) ∧
          (∀ j : Σ i, σ i, Algebra.IsStandardSmoothOfRelativeDimension 1 D
            (D ⊗[R0] M.model (Sum.inr j))) ∧
          ∃ F : A.FiniteAffineRestrictionFunctorData M D,
            F.HasOpenRestrictions ∧ F.HasIntersectionPushouts

theorem mixedRelOne_restrictionModels_to_gluingModels
    (U : ι → A.carrier.affineOpens)
    (h : A.FiniteAffineFamilyHasMixedRelOneRestrictionModels U) :
    A.FiniteAffineFamilyHasMixedRelOneGluingModels U := by
  obtain ⟨σ,hσ,R0,hR0,hN,M,D,hD,hDN,hsm,hrel,⟨F⟩⟩ := h
  letI := hN
  obtain ⟨E,hDE,hE,T,hT,hK,hopen,hpush⟩ := F.exists_common_glue_stage hD
  let K := flattenCoefficientStage E T
  let hDK : D ≤ K := hDE.trans (le_flattenCoefficientStage E T)
  let G := (F.extend hDE).extend (le_flattenCoefficientStage E T)
  refine ⟨σ,hσ,R0,hR0,hN,M,K,hK,isNoetherianRing_of_fg hK,?_,?_,G,hopen,hpush⟩
  · intro k
    letI := hsm k
    exact smooth_coefficient_stage_mono (B := M.model k) hDK
  · intro j
    letI := hrel j
    exact standardSmooth_relativeDimension_coefficient_stage_mono
      (B := M.model (Sum.inr j)) 1 hDK

/-- No coefficient-model, open-immersion or triple-comparison premises:
all inputs are produced from the actual original smooth proper family. -/
theorem exists_tripleRefinedAtlas_mixed_gluing_models
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧
      ∃ P : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2),
        A.FiniteAffineFamilyHasMixedRelOneGluingModels
          (A.tripleRefinedAtlasFamily U P) := by
  obtain ⟨s,U,hcover,P,hm⟩ := A.exists_tripleRefinedAtlas_mixed_restriction_models
  exact ⟨s,U,hcover,P,A.mixedRelOne_restrictionModels_to_gluingModels _ hm⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedRelOne_restrictionModels_to_gluingModels
#print axioms VasiuICM.AbelianSchemeCore.exists_tripleRefinedAtlas_mixed_gluing_models
