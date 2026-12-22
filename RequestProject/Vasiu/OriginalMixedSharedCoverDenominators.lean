import RequestProject.Vasiu.OriginalAffineSharedCoverDenominators
import RequestProject.Vasiu.OriginalMixedRelativeDimensionModelProducer

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Only the outer charts carry the original denominator families; the
SAME mixed model includes their distinguished principal pieces separately. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (σ : ∀ i, Finset Γ(A.carrier,(U i).1))
  {R0 : Subalgebra ℤ R}

def mixedPrincipalRestrictionIndex (j : Σ i, σ i) :
    A.AffineFamilyRestrictionIndex (A.mixedStandardPrincipalFamily U σ) :=
  ⟨(Sum.inl j.1,Sum.inr j), A.carrier.basicOpen_le j.2.1⟩

def MixedFamilyHasSharedCoverDenominators
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (D : Subalgebra R0 R) : Prop :=
  ∃ E : Subalgebra R0 R, D ≤ E ∧ E.FG ∧
    ∃ b : ∀ i, σ i → M.stageRing E (Sum.inl i),
      (∀ i j, M.iso (Sum.inl i) (tensorCoefficientMap E (b i j)) = j.1) ∧
      ∀ i, Ideal.span (Set.range (b i)) = ⊤

 theorem mixedFamily_shared_cover_denominators
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (D : Subalgebra R0 R) (hD : D.FG)
    (hσ : ∀ i, Ideal.span (σ i : Set Γ(A.carrier,(U i).1)) = ⊤) :
    A.MixedFamilyHasSharedCoverDenominators U σ M D := by
  letI (i : ι) : Algebra R Γ(A.carrier,(U i).1) := A.hom.sectionsAlgebra (U i).1
  letI (k : ι ⊕ (Σ i, σ i)) : Algebra R Γ(A.carrier,(A.mixedStandardPrincipalFamily U σ k).1) :=
    A.hom.sectionsAlgebra (A.mixedStandardPrincipalFamily U σ k).1
  have hc (i : ι) : Ideal.span (Set.range (fun j : σ i => j.1)) = ⊤ := by
    have hr : Set.range (fun j : σ i => j.1) = (σ i : Set Γ(A.carrier,(U i).1)) := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact j.2
      · intro hx
        exact ⟨⟨x,hx⟩,rfl⟩
    rw [hr]
    exact hσ i
  exact finite_family_principal_cover_models_descend
    (fun i => M.model (Sum.inl i)) (fun i => Γ(A.carrier,(U i).1))
    (fun i => σ i) (fun i => (M.iso (Sum.inl i)).toRingEquiv)
    (fun i j => j.1) hc D hD

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedPrincipalRestrictionIndex
#print axioms VasiuICM.AbelianSchemeCore.mixedFamily_shared_cover_denominators
