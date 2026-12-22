import RequestProject.Vasiu.OriginalAffineAtlasCommonNoetherianModels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A common coefficient model for any actual finite affine-open family.
This includes finite principal overlap refinements with their literal structural algebras. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι]

def finiteAffineFamilyAlgebra (U : ι → A.carrier.affineOpens) (i : ι) :
    Algebra R Γ(A.carrier,(U i).1) := A.hom.sectionsAlgebra (U i).1

theorem finiteAffineFamily_finitePresentation (U : ι → A.carrier.affineOpens) (i : ι) :
    letI := A.finiteAffineFamilyAlgebra U i
    Algebra.FinitePresentation R Γ(A.carrier,(U i).1) :=
  A.affineAtlas_sections_finitePresentation (U i)

def FiniteAffineFamilyHasCommonNoetherianModels (U : ι → A.carrier.affineOpens)
    (R0 : Subalgebra ℤ R) : Prop :=
  ∀ i,
    letI := A.finiteAffineFamilyAlgebra U i
    HasPolynomialNoetherianModel R0 Γ(A.carrier,(U i).1)

theorem finiteAffineFamily_common_noetherian_models (U : ι → A.carrier.affineOpens) :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      A.FiniteAffineFamilyHasCommonNoetherianModels U R0 := by
  have hh := @exists_finitePresentation_family_common_noetherian_model
    R inferInstance ι inferInstance (fun i => Γ(A.carrier,(U i).1))
    (fun i => inferInstance) (fun i => A.finiteAffineFamilyAlgebra U i)
    (fun i => A.finiteAffineFamily_finitePresentation U i)
  obtain ⟨R0,hfg,hn,hm⟩ := hh
  refine ⟨R0,hfg,hn,?_⟩
  intro i
  exact hm i

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineFamily_common_noetherian_models
