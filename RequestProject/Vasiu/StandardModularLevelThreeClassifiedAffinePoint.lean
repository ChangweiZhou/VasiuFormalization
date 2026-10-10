import RequestProject.Vasiu.StandardModularLevelThreeClassifiedMarkedPoint
import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeMarking

/-! # The exact classified-point conclusion for fixed affine coordinates

Named definitions retain the actual marked equation, its original intrinsic
point, and the complete unique-classifier proposition. Their use keeps the
dependent projective comparisons out of the coordinate-extraction kernel check.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory NeronModelInfra WeierstrassCubic
open VasiuFLT.ModularCurve

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]

/-- The full original unique-map, unique-change and ordered-marking conclusion. -/
def OriginalMarkedDrinfeldClassification (M : MarkedPresentation T)
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T) : Prop :=
  ∃! phi : CoordinateRing R →ₐ[R] T,
    ∃! C : WeierstrassCurve.VariableChange T,
      ∃ hC : (originalMarkedPullback R phi).variableChange C = M,
        ((originalMarkedPullback R phi).drinfeldPointsEquivOfChange
            M C hC 3 T b).1.1.1 = (originalMarkedPullback R phi).firstSection ∧
        ((originalMarkedPullback R phi).drinfeldPointsEquivOfChange
            M C hC 3 T b).1.2.1 = (originalMarkedPullback R phi).secondSection

theorem originalMarkedDrinfeldClassification_of_marking
    (M : MarkedPresentation T)
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection) :
    OriginalMarkedDrinfeldClassification R M b :=
  existsUnique_originalMarkedPullback_withMarkedPoint R M b hfirst hsecond

/-- The original equation with its extracted affine coordinate marking. -/
def affineMarkedPresentation (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (f g : AffineCoordinateRing W →ₐ[T] T)
    (hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g)) : MarkedPresentation T :=
  ⟨W, hu, affineCoordinateMarking W f g, hL⟩

@[simp] theorem affineMarkedPresentation_firstSection (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (f g : AffineCoordinateRing W →ₐ[T] T)
    (hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g)) :
    (affineMarkedPresentation W hu f g hL).firstSection = affineAlgSection W f := by
  change affineAlgSection W (affineEquationAlgHom W hL.equation_P) = _
  have hcoord : affineEquationAlgHom W hL.equation_P = f := by
    apply affineCoordinateAlgHom_ext W <;>
      simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y, affineCoordinateMarking]
  rw [hcoord]

@[simp] theorem affineMarkedPresentation_secondSection (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (f g : AffineCoordinateRing W →ₐ[T] T)
    (hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g)) :
    (affineMarkedPresentation W hu f g hL).secondSection = affineAlgSection W g := by
  change affineAlgSection W (affineEquationAlgHom W hL.equation_Q) = _
  have hcoord : affineEquationAlgHom W hL.equation_Q = g := by
    apply affineCoordinateAlgHom_ext W <;>
      simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y, affineCoordinateMarking]
  rw [hcoord]

/-- The same intrinsic point on the definitionally identical marked curve. -/
def affineMarkedDrinfeldPoint (W : WeierstrassCurve T) [W.IsElliptic]
    (hu : IsUnit ((3 : T) * W.Δ)) (f g : AffineCoordinateRing W →ₐ[T] T)
    (hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g))
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T) :
    (projectiveCommGroupScheme (affineMarkedPresentation W hu f g hL).curve).DrinfeldPoints
      (R := T) 3 T := b

@[simp] theorem affineMarkedDrinfeldPoint_fst (W : WeierstrassCurve T) [W.IsElliptic]
    (hu : IsUnit ((3 : T) * W.Δ)) (f g : AffineCoordinateRing W →ₐ[T] T)
    (hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g))
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T) :
    (affineMarkedDrinfeldPoint W hu f g hL b).1.1.1 = b.1.1.1 := rfl

@[simp] theorem affineMarkedDrinfeldPoint_snd (W : WeierstrassCurve T) [W.IsElliptic]
    (hu : IsUnit ((3 : T) * W.Δ)) (f g : AffineCoordinateRing W →ₐ[T] T)
    (hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g))
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T) :
    (affineMarkedDrinfeldPoint W hu f g hL b).1.2.1 = b.1.2.1 := rfl

/-- Fixed affine coordinates retain the full unique classifier and actual marking. -/
theorem affineMarkedDrinfeldPoint_classification (W : WeierstrassCurve T) [W.IsElliptic]
    (hu : IsUnit ((3 : T) * W.Δ)) (f g : AffineCoordinateRing W →ₐ[T] T)
    (hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g))
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T)
    (hf : (affineGroupSection W f).1 = b.1.1.1)
    (hg : (affineGroupSection W g).1 = b.1.2.1) :
    OriginalMarkedDrinfeldClassification R (affineMarkedPresentation W hu f g hL)
      (affineMarkedDrinfeldPoint W hu f g hL b) := by
  apply originalMarkedDrinfeldClassification_of_marking R
    (affineMarkedPresentation W hu f g hL) (affineMarkedDrinfeldPoint W hu f g hL b)
  · rw [affineMarkedDrinfeldPoint_fst, affineMarkedPresentation_firstSection]
    exact hf.symm
  · rw [affineMarkedDrinfeldPoint_snd, affineMarkedPresentation_secondSection]
    exact hg.symm

end VasiuICM.StandardModularIntegralLevelThree
