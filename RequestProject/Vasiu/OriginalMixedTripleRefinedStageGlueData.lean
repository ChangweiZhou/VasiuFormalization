import RequestProject.Vasiu.OriginalStageAtlasGlueData
import RequestProject.Vasiu.OriginalTripleRefinedAtlasModels
import RequestProject.Vasiu.OriginalRestrictionStageProperties
import RequestProject.Vasiu.OriginalMixedRelativeDimensionModelProducer

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The ACTUAL mixed-family chart/pair/triple labels of the principal-refined atlas, with the additional Sum.inl injection feed
native Scheme.GlueData. Only the two independently produced stage properties
are inputs; all label equalities and gluing transitions are constructed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {s : Finset A.carrier} (U : s → A.carrier.affineOpens)
  (P : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
  (σ : ∀ i : A.TripleRefinedAtlasIndex U P,
    Finset Γ(A.carrier,(A.tripleRefinedAtlasFamily U P i).1))
  {R0 : Subalgebra ℤ R}
  {M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily (A.tripleRefinedAtlasFamily U P) σ) R0}
  {D : Subalgebra R0 R}

def mixedTripleRefinedStageGlueData (F : A.FiniteAffineRestrictionFunctorData M D)
    (ho : F.HasOpenRestrictions) (hP : F.HasIntersectionPushouts) : Scheme.GlueData := by
  let c (i : s) : (A.TripleRefinedAtlasIndex U P) ⊕ (Σ j, σ j) := .inl (.inl (.inl i))
  let p (i j : s) : (A.TripleRefinedAtlasIndex U P) ⊕ (Σ j, σ j) := .inl (.inl (.inr (.inl (i,j))))
  let t (i j k : s) : (A.TripleRefinedAtlasIndex U P) ⊕ (Σ j, σ j) := .inl (.inr (i,j,k))
  refine F.stageAtlasGlueData c p t (fun i j => rfl) (fun i j k => rfl) ?_ ?_
  · intro i j
    exact ho ⟨(c i,p i j),inf_le_left⟩
  · intro i j k
    exact hP ⟨(c i,p i j,p i k,t i j k),
      inf_le_left,inf_le_left,inf_le_left,inf_le_right,rfl⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedTripleRefinedStageGlueData
