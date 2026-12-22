import RequestProject.Vasiu.OriginalAffineStageRing
import RequestProject.Vasiu.FiniteFamilyPrincipalCoverModelDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! All actual source-chart covers retain one shared denominator stage.
No claim about images of stage piece maps is built into this certificate. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

def FiniteAffineFamilyHasSharedCoverDenominators
    (M : A.FiniteAffineFamilyPolynomialModelData U R0) (D : Subalgebra R0 R)
    (s : ∀ i, Finset Γ(A.carrier,(U i).1)) : Prop :=
  ∃ E : Subalgebra R0 R, D ≤ E ∧ E.FG ∧
    ∃ b : ∀ i, s i → M.stageRing E i,
      (∀ i j, M.iso i (tensorCoefficientMap E (b i j)) = j.1) ∧
      ∀ i, Ideal.span (Set.range (b i)) = ⊤

 theorem finiteAffineFamily_shared_cover_denominators
    (M : A.FiniteAffineFamilyPolynomialModelData U R0) (D : Subalgebra R0 R) (hD : D.FG)
    (s : ∀ i, Finset Γ(A.carrier,(U i).1))
    (hs : ∀ i, Ideal.span (s i : Set Γ(A.carrier,(U i).1)) = ⊤) :
    A.FiniteAffineFamilyHasSharedCoverDenominators M D s := by
  letI (i : ι) : Algebra R Γ(A.carrier,(U i).1) := A.hom.sectionsAlgebra (U i).1
  have hr (i : ι) : Set.range (fun j : s i => j.1) = (s i : Set Γ(A.carrier,(U i).1)) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact j.2
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  have hc (i : ι) : Ideal.span (Set.range (fun j : s i => j.1)) = ⊤ := by
    rw [hr]
    exact hs i
  exact finite_family_principal_cover_models_descend M.model
    (fun i => Γ(A.carrier,(U i).1)) (fun i => s i)
    (fun i => (M.iso i).toRingEquiv) (fun i j => j.1) hc D hD

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineFamily_shared_cover_denominators
