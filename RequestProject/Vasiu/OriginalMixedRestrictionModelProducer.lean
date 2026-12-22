import RequestProject.Vasiu.OriginalMixedRelativeDimensionModelProducer
import RequestProject.Vasiu.OriginalAffineRestrictionFunctorDescent
import RequestProject.Vasiu.RelativeDimensionCoefficientStageMonotonicity

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! SAME mixed original polynomial models, smooth/relative-one data, and all
actual restriction maps with literal identity/composition equations over ONE
finite noetherian coefficient stage. No scheme gluing is asserted. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι]

def FiniteAffineFamilyHasMixedRelOneRestrictionModels (U : ι → A.carrier.affineOpens) : Prop :=
  ∃ s : ∀ i, Finset Γ(A.carrier,(U i).1),
    (∀ i, Ideal.span (s i : Set Γ(A.carrier,(U i).1)) = ⊤) ∧
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U s) R0,
        ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
          (∀ k : ι ⊕ (Σ i, (s i)), Algebra.Smooth D (D ⊗[R0] M.model k)) ∧
          (∀ j : Σ i, (s i), Algebra.IsStandardSmoothOfRelativeDimension 1 D
            (D ⊗[R0] M.model (Sum.inr j))) ∧
          Nonempty (A.FiniteAffineRestrictionFunctorData M D)

theorem finiteAffineFamily_exists_mixed_relOne_restriction_models
    [SmoothOfRelativeDimension 1 A.hom] (U : ι → A.carrier.affineOpens) :
    A.FiniteAffineFamilyHasMixedRelOneRestrictionModels U := by
  classical
  obtain ⟨s,hs,R0,hR0,hnoeth,M,D,hD,hDn,hsm,hrel⟩ :=
    A.finiteAffineFamily_exists_mixed_relOne_models U
  letI := hnoeth
  obtain ⟨E,hDE,hE,⟨F⟩⟩ := A.finite_affine_restriction_functor_descends
    (A.mixedStandardPrincipalFamily U s) R0 M D hD
  refine ⟨s,hs,R0,hR0,hnoeth,M,E,hE,isNoetherianRing_of_fg hE,?_,?_,⟨F⟩⟩
  · intro k
    letI := hsm k
    exact smooth_coefficient_stage_mono (B := M.model k) hDE
  · intro j
    letI := hrel j
    exact standardSmooth_relativeDimension_coefficient_stage_mono
      (B := M.model (Sum.inr j)) 1 hDE

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineFamily_exists_mixed_relOne_restriction_models
