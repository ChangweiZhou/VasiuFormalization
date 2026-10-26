import RequestProject.Vasiu.ProjectiveLineModel
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Actual two-chart cover, adapted from exact arithmetic-cohomology
bacd8e777db85d54809ede1730f61c6b8a5e5809:
P1Scheme blob 0e761f434f83c70ab4232a2581e2f3e9fe7500cb, lines 206–215;
P1Charts blob 5d626e952ef0844e320a23f1314f32276766b371, lines 32–46.
Original proof bodies retained; finite-map affine preimage wrapper added.
-/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace VasiuICM.ProjectiveLine
variable {R : Type u} [CommRing R]

lemma adjoin_Xc_eq_top :
    Algebra.adjoin (P1Grading R 0) (Set.range (Xc (R := R))) = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  clear ‹p ∈ ⊤›
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _
      (⟨C a, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ a)⟩ : P1Grading R 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p k hp => exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)


variable (R)

/-- The standard open `U₀ = D₊(X₀)`. -/
abbrev U₀ : (P1Proj R).Opens := Proj.basicOpen (P1Grading R) (Xc 0)

/-- The standard open `U₁ = D₊(X₁)`. -/
abbrev U₁ : (P1Proj R).Opens := Proj.basicOpen (P1Grading R) (Xc 1)

/-- **The two standard opens cover `ℙ¹_R`.** -/
theorem P1_cover : U₀ R ⊔ U₁ R = ⊤ := by
  have := Proj.iSup_basicOpen_eq_top' (P1Grading R) (Xc (R := R))
    (fun i => ⟨1, Xc_mem i⟩) adjoin_Xc_eq_top
  rw [← this]
  apply le_antisymm
  · exact sup_le (le_iSup (fun i => Proj.basicOpen (P1Grading R) (Xc i)) 0)
      (le_iSup (fun i => Proj.basicOpen (P1Grading R) (Xc i)) 1)
  · exact iSup_le fun i => by fin_cases i; exacts [le_sup_left, le_sup_right]


theorem finite_preimage_standardCharts {X : Scheme.{u}}
    (g : X ⟶ P1Proj R) [IsFinite g] :
    IsAffineOpen (g ⁻¹ᵁ U₀ R) ∧ IsAffineOpen (g ⁻¹ᵁ U₁ R) ∧
      (g ⁻¹ᵁ U₀ R) ⊔ (g ⁻¹ᵁ U₁ R) = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Proj.isAffineOpen_basicOpen (P1Grading R) (Xc 0) (Xc_mem 0) one_pos).preimage g
  · exact (Proj.isAffineOpen_basicOpen (P1Grading R) (Xc 1) (Xc_mem 1) one_pos).preimage g
  · rw [← Scheme.Hom.preimage_sup, P1_cover, Scheme.Hom.preimage_top]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.P1_cover
#print axioms VasiuICM.ProjectiveLine.finite_preimage_standardCharts
