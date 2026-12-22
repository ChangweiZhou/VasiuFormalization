import RequestProject.Vasiu.KernelRelationTranslationOpenCover
import RequestProject.Verified.FpqcMorphismDescentGeneral
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Universal invariant descent from a proved actual finite étale graph
quotient. No affine-source or invariant-ring presentation is required. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {X Y Z : Scheme} (q : X ⟶ Y) {I : Type}
variable (a : I → (X ⟶ X)) (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)
variable [IsIso (Sigma.desc l)] [IsFinite q] [Etale q] [Surjective q]

include hf hs in
theorem kernelGraph_invariant_descent (f : X ⟶ Z) (hinv : ∀ i, a i ≫ f = f) :
    ∃! g : Y ⟶ Z, q ≫ g = f := by
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target q f
  apply (cancel_epi (Sigma.desc l)).mp
  apply Sigma.hom_ext
  intro i
  simp only [← Category.assoc,Sigma.ι_desc,hf,hs,Category.id_comp,hinv]

#print axioms kernelGraph_invariant_descent
end VasiuICM
