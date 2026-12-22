import RequestProject.Vasiu.OriginalFiniteAffineFamilyNoetherianModels
import RequestProject.Vasiu.OriginalFiniteAffineModelsCommonSmoothStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Chosen actual polynomial models retain their literal original-chart
comparison maps, and all become smooth at one constructed coefficient stage. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι]

structure FiniteAffineFamilyPolynomialModelData
    (U : ι → A.carrier.affineOpens) (R0 : Subalgebra ℤ R) where
  n : ι → ℕ
  m : ι → ℕ
  p : ∀ i, Fin (m i) → MvPolynomial (Fin (n i)) R0
  fp : ∀ i, Algebra.FinitePresentation R0
    (MvPolynomial (Fin (n i)) R0 ⧸ Ideal.span (Set.range (p i)))
  iso : ∀ i, letI := A.hom.sectionsAlgebra (U i).1
    R ⊗[R0] (MvPolynomial (Fin (n i)) R0 ⧸ Ideal.span (Set.range (p i))) ≃ₐ[R]
      Γ(A.carrier,(U i).1)

namespace FiniteAffineFamilyPolynomialModelData
variable {A} {U : ι → A.carrier.affineOpens} {R0 : Subalgebra ℤ R}

abbrev model (M : A.FiniteAffineFamilyPolynomialModelData U R0) (i : ι) :=
  MvPolynomial (Fin (M.n i)) R0 ⧸ Ideal.span (Set.range (M.p i))

instance model_commRing (M : A.FiniteAffineFamilyPolynomialModelData U R0) (i : ι) :
    CommRing (M.model i) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin (M.n i)) R0 ⧸ Ideal.span (Set.range (M.p i))))

instance model_algebra (M : A.FiniteAffineFamilyPolynomialModelData U R0) (i : ι) :
    Algebra R0 (M.model i) :=
  inferInstanceAs (Algebra R0 (MvPolynomial (Fin (M.n i)) R0 ⧸ Ideal.span (Set.range (M.p i))))

instance model_finitePresentation (M : A.FiniteAffineFamilyPolynomialModelData U R0) (i : ι) :
    Algebra.FinitePresentation R0 (M.model i) := M.fp i

end FiniteAffineFamilyPolynomialModelData

theorem nonempty_finiteAffineFamilyPolynomialModelData
    (U : ι → A.carrier.affineOpens) (R0 : Subalgebra ℤ R)
    (h : A.FiniteAffineFamilyHasCommonNoetherianModels U R0) :
    Nonempty (A.FiniteAffineFamilyPolynomialModelData U R0) := by
  classical
  choose n m p hfp he using h
  exact ⟨⟨n,m,p,hfp,fun i => Classical.choice (he i)⟩⟩

/-- Chosen models plus the one actual smooth coefficient enlargement. -/
def FiniteAffineFamilyHasCommonSmoothModels
    (U : ι → A.carrier.affineOpens) (R0 : Subalgebra ℤ R) : Prop :=
  ∃ M : A.FiniteAffineFamilyPolynomialModelData U R0,
    ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
      ∀ i : ι, Algebra.Smooth D (D ⊗[R0] M.model i)

theorem finiteAffineFamily_common_models_become_smooth
    (U : ι → A.carrier.affineOpens) (R0 : Subalgebra ℤ R)
    [IsNoetherianRing R0]
    (h : A.FiniteAffineFamilyHasCommonNoetherianModels U R0) :
    A.FiniteAffineFamilyHasCommonSmoothModels U R0 := by
  classical
  let M := Classical.choice (A.nonempty_finiteAffineFamilyPolynomialModelData U R0 h)
  obtain ⟨D,hbot,hD,hDn,hsm⟩ := A.finite_affine_models_common_smooth_stage
    R0 U M.model M.iso ⊥ Subalgebra.fg_bot
  exact ⟨M,D,hD,hDn,hsm⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.nonempty_finiteAffineFamilyPolynomialModelData
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineFamily_common_models_become_smooth
