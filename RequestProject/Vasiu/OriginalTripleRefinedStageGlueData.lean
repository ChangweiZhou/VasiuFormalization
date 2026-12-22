import RequestProject.Vasiu.OriginalStageAtlasGlueData
import RequestProject.Vasiu.OriginalTripleRefinedAtlasModels
import RequestProject.Vasiu.OriginalRestrictionStageProperties

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The ACTUAL chart/pair/triple labels of the principal-refined atlas feed
native Scheme.GlueData. Only the two independently produced stage properties
are inputs; all label equalities and gluing transitions are constructed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {s : Finset A.carrier} (U : s → A.carrier.affineOpens)
  (P : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
  {R0 : Subalgebra ℤ R}
  {M : A.FiniteAffineFamilyPolynomialModelData (A.tripleRefinedAtlasFamily U P) R0}
  {D : Subalgebra R0 R}

def tripleRefinedStageGlueData (F : A.FiniteAffineRestrictionFunctorData M D)
    (ho : F.HasOpenRestrictions) (hP : F.HasIntersectionPushouts) : Scheme.GlueData := by
  let c (i : s) : A.TripleRefinedAtlasIndex U P := .inl (.inl i)
  let p (i j : s) : A.TripleRefinedAtlasIndex U P := .inl (.inr (.inl (i,j)))
  let t (i j k : s) : A.TripleRefinedAtlasIndex U P := .inr (i,j,k)
  refine F.stageAtlasGlueData c p t (fun i j => rfl) (fun i j k => rfl) ?_ ?_
  · intro i j
    exact ho ⟨(c i,p i j),inf_le_left⟩
  · intro i j k
    exact hP ⟨(c i,p i j,p i k,t i j k),
      inf_le_left,inf_le_left,inf_le_left,inf_le_right,rfl⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.tripleRefinedStageGlueData
