import RequestProject.Vasiu.OriginalFiniteAffineFamilySmoothModelData
import RequestProject.Vasiu.OriginalPrincipalRefinedAtlasModels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original atlas, all pair overlaps, and chosen common principal
pieces have constructed models simultaneously smooth over one finite
noetherian coefficient enlargement. Restriction gluing and properness remain
separate obligations. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

def HasPrincipalRefinedAtlasCommonSmoothModels : Prop :=
  ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
    (⨆ i, (U i).1) = ⊤ ∧
    ∃ (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
      (R0 : Subalgebra ℤ R), R0.FG ∧ IsNoetherianRing R0 ∧
      A.FiniteAffineFamilyHasCommonSmoothModels (A.principalRefinedAtlasFamily U D) R0

theorem exists_principalRefinedAtlas_common_smooth_models
    [SmoothOfRelativeDimension 1 A.hom] :
    A.HasPrincipalRefinedAtlasCommonSmoothModels := by
  classical
  obtain ⟨s,U,hcover,D,R0,hfg,hn,hm⟩ := A.exists_principalRefinedAtlas_common_models
  letI := hn
  exact ⟨s,U,hcover,D,R0,hfg,hn,
    A.finiteAffineFamily_common_models_become_smooth (A.principalRefinedAtlasFamily U D) R0 hm⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_principalRefinedAtlas_common_smooth_models
