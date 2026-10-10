import RequestProject.Vasiu.StandardModularLevelThreeMarkedDrinfeldComparison
import RequestProject.Vasiu.StandardModularLevelThreeMarkedPresentationBaseChange
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldBaseMarking

/-! # Actual marked coordinate sections under arbitrary coefficient maps

The literal affine quotient evaluations commute with coefficient change.
The cartesian family square then identifies the sections of the coefficient-
pulled intrinsic basis with the original mapped coordinate marking.
-/

set_option autoImplicit false
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
open AlgebraicGeometry CategoryTheory WeierstrassCubic

universe u

local instance classifiedBaseMarking_separated {A : Type u} [CommRing A]
    (W : WeierstrassCurve A) [W.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  change IsSeparated (structureMorphism W)
  dsimp only [structureMorphism]
  infer_instance

namespace MarkedPresentation

variable {A B : Type u} [CommRing A] [CommRing B]

private theorem affineEquationEval_coefficient (W : WeierstrassCurve A)
    (f : A →+* B) {x y : A} (h : W.toAffine.Equation x y) :
    (affineEquationAlgHom (W.map f) (h.map f)).toRingHom.comp
        (affineCoefficientMap W f) =
      f.comp (affineEquationAlgHom W h).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change affineEquationAlgHom (W.map f) (h.map f)
          (affineCoefficientMap W f (algebraMap A (AffineCoordinateRing W) a)) =
        f (affineEquationAlgHom W h (algebraMap A (AffineCoordinateRing W) a))
      simp only [affineCoefficientMap_base, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
    · change affineEquationAlgHom (W.map f) (h.map f)
        (affineCoefficientMap W f (affineX W)) = f (affineEquationAlgHom W h (affineX W))
      rw [affineCoefficientMap_X, affineEquationAlgHom_X, affineEquationAlgHom_X]
  · change affineEquationAlgHom (W.map f) (h.map f)
      (affineCoefficientMap W f (affineY W)) = f (affineEquationAlgHom W h (affineY W))
    rw [affineCoefficientMap_Y, affineEquationAlgHom_Y, affineEquationAlgHom_Y]

private theorem affineEquationSection_coefficientRing (W : WeierstrassCurve A)
    (f : A →+* B) {x y : A} (h : W.toAffine.Equation x y) :
    affineAlgSection (W.map f) (affineEquationAlgHom (W.map f) (h.map f)) ≫
        projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom f) ≫ affineAlgSection W (affineEquationAlgHom W h) := by
  simp only [affineAlgSection, Category.assoc,
    affineChartInclusion_projectiveCoefficientMap]
  rw [← Category.assoc, ← Spec.map_comp]
  conv_rhs => rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (affineEquationEval_coefficient W f h)

/-- The first literal coordinate section commutes with arbitrary coefficient maps. -/
@[reassoc] theorem firstSection_coefficient (P : MarkedPresentation A) (f : A →+* B) :
    (P.map f).firstSection ≫ projectiveCoefficientMap P.curve f =
      Spec.map (CommRingCat.ofHom f) ≫ P.firstSection :=
  affineEquationSection_coefficientRing P.curve f P.isLevel.equation_P

/-- The second literal coordinate section commutes with arbitrary coefficient maps. -/
@[reassoc] theorem secondSection_coefficient (P : MarkedPresentation A) (f : A →+* B) :
    (P.map f).secondSection ≫ projectiveCoefficientMap P.curve f =
      Spec.map (CommRingCat.ofHom f) ≫ P.secondSection :=
  affineEquationSection_coefficientRing P.curve f P.isLevel.equation_Q

/-- Coefficient base change retains both prescribed sections of an actual basis. -/
theorem coefficientDrinfeldBaseMarking_sections (P : MarkedPresentation A)
    (f : A →+* B)
    (b : (projectiveCommGroupScheme P.curve).DrinfeldPoints (R := A) 3 A)
    (hfirst : b.1.1.1 = P.firstSection) (hsecond : b.1.2.1 = P.secondSection) :
    (coefficientDrinfeldBaseMarking P.curve f 3 b).1.1.1 = (P.map f).firstSection ∧
      (coefficientDrinfeldBaseMarking P.curve f 3 b).1.2.1 = (P.map f).secondSection := by
  letI : Algebra A B := ((algebraMap B B).comp f).toAlgebra
  have he := coefficientDrinfeldBaseMarking_equiv P.curve f 3 b
  have hP := congrArg
    (fun q : (projectiveCommGroupScheme P.curve).DrinfeldPoints (R := A) 3 B =>
      q.1.1.1) he
  have hQ := congrArg
    (fun q : (projectiveCommGroupScheme P.curve).DrinfeldPoints (R := A) 3 B =>
      q.1.2.1) he
  change (coefficientDrinfeldBaseMarking P.curve f 3 b).1.1.1 ≫
    projectiveCoefficientMap P.curve f = Spec.map (CommRingCat.ofHom f) ≫ b.1.1.1 at hP
  change (coefficientDrinfeldBaseMarking P.curve f 3 b).1.2.1 ≫
    projectiveCoefficientMap P.curve f = Spec.map (CommRingCat.ofHom f) ≫ b.1.2.1 at hQ
  have hself : Spec.map (CommRingCat.ofHom (algebraMap B B)) =
      𝟙 (Spec (CommRingCat.of B)) := by
    change Spec.map (𝟙 (CommRingCat.of B)) = _
    exact Spec.map_id _
  constructor
  · apply (projectiveCoefficient_isPullback P.curve f).hom_ext
    · exact hP.trans ((congrArg (fun s => Spec.map (CommRingCat.ofHom f) ≫ s)
        hfirst).trans (firstSection_coefficient P f).symm)
    · exact (coefficientDrinfeldBaseMarking P.curve f 3 b).1.1.2.trans
        (hself.trans (affineAlgSection_over (P.map f).curve _).symm)
  · apply (projectiveCoefficient_isPullback P.curve f).hom_ext
    · exact hQ.trans ((congrArg (fun s => Spec.map (CommRingCat.ofHom f) ≫ s)
        hsecond).trans (secondSection_coefficient P f).symm)
    · exact (coefficientDrinfeldBaseMarking P.curve f 3 b).1.2.2.trans
        (hself.trans (affineAlgSection_over (P.map f).curve _).symm)

end MarkedPresentation

end VasiuICM.StandardModularIntegralLevelThree
