import RequestProject.Vasiu.OriginalFiniteAffineFamilySmoothModelData
import RequestProject.Vasiu.OriginalPrincipalSectionsRelativeDimension
import RequestProject.Vasiu.FiniteFamilyActualRelativeDimensionStage
import RequestProject.Vasiu.OriginalPrincipalRefinedAtlasModels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Constructed models of an actual finite principal refinement, all standard
smooth of relative dimension ONE over a single finite noetherian coefficient
stage. Entire original charts are not asserted to be standard smooth. No
scheme gluing, properness descent, or genus descent is asserted. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι]

def standardPrincipalRefinementFamily (U : ι → A.carrier.affineOpens)
    (s : ∀ i, Finset Γ(A.carrier,(U i).1)) :
    (Σ i, (s i)) → A.carrier.affineOpens :=
  fun j => ⟨A.carrier.basicOpen (j.2 : Γ(A.carrier,(U j.1).1)),
    (U j.1).2.basicOpen (j.2 : Γ(A.carrier,(U j.1).1))⟩

/-- Explicit finite principal refinements, actual polynomial models and their
original comparison isomorphisms, and the one common relative-dimension stage. -/
def FiniteAffineFamilyHasRelOneRefinedModels (U : ι → A.carrier.affineOpens) : Prop :=
  ∃ s : ∀ i, Finset Γ(A.carrier,(U i).1),
    (∀ i, Ideal.span (s i : Set Γ(A.carrier,(U i).1)) = ⊤) ∧
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ M : A.FiniteAffineFamilyPolynomialModelData (A.standardPrincipalRefinementFamily U s) R0,
        ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
          ∀ j : Σ i, (s i),
            Algebra.IsStandardSmoothOfRelativeDimension 1 D (D ⊗[R0] M.model j)

theorem finiteAffineFamily_exists_relOne_refined_models
    [SmoothOfRelativeDimension 1 A.hom] (U : ι → A.carrier.affineOpens) :
    A.FiniteAffineFamilyHasRelOneRefinedModels U := by
  classical
  have hcover (i : ι) := A.affineAtlas_finite_standardSmooth_relOne_principal_cover (U i)
  choose s hs hrel using hcover
  let V := A.standardPrincipalRefinementFamily U s
  obtain ⟨R0,hR0,hnoeth,hmodel⟩ := A.finiteAffineFamily_common_noetherian_models V
  letI := hnoeth
  let M := Classical.choice (A.nonempty_finiteAffineFamilyPolynomialModelData V R0 hmodel)
  have hsm (j : Σ i, (s i)) :
      Algebra.IsStandardSmoothOfRelativeDimension 1 R (R ⊗[R0] M.model j) := by
    letI := A.hom.sectionsAlgebra (U j.1).1
    letI := A.hom.sectionsAlgebra (V j).1
    letI : Algebra.IsStandardSmoothOfRelativeDimension 1 R Γ(A.carrier,(V j).1) :=
      A.affineAtlas_principal_sections_standardSmooth_relativeDimension 1 (U j.1) j.2
        (hrel j.1 j.2 j.2.property)
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) (R := R)
      (S := Γ(A.carrier,(V j).1)) (T := R ⊗[R0] M.model j) (M.iso j).symm
  letI := hsm
  obtain ⟨D,hbot,hD,hDn,hDs⟩ := finite_family_exists_actual_common_relative_dimension_stage
    1 R0 R M.model ⊥ Subalgebra.fg_bot
  exact ⟨s,hs,R0,hR0,hnoeth,M,D,hD,hDn,hDs⟩

def HasPrincipalRefinedAtlasRelOneModels : Prop :=
  ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
    (⨆ i, (U i).1) = ⊤ ∧
    ∃ D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2),
      A.FiniteAffineFamilyHasRelOneRefinedModels (A.principalRefinedAtlasFamily U D)

theorem exists_principalRefinedAtlas_relOne_models
    [SmoothOfRelativeDimension 1 A.hom] : A.HasPrincipalRefinedAtlasRelOneModels := by
  classical
  obtain ⟨s,U,hcover,D,R0,hfg,hn,hm⟩ := A.exists_principalRefinedAtlas_common_models
  exact ⟨s,U,hcover,D,
    A.finiteAffineFamily_exists_relOne_refined_models (A.principalRefinedAtlasFamily U D)⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineFamily_exists_relOne_refined_models
#print axioms VasiuICM.AbelianSchemeCore.exists_principalRefinedAtlas_relOne_models
