import RequestProject.Vasiu.StandardModularUniversalCoordinateMarking
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections

/-! # Global three-annihilation of the original distinguished sections

The tangent computations take place over the original `CoordinateRing R`.
The conclusions are equalities of actual scheme morphisms, so they remain
valid over nonreduced bases. No detection on geometric points is used.

The sections use the same quotient evaluation and affine chart inclusion as
`affinePointToSection`. Defining them directly from their equations also
includes the zero coefficient ring, where the base scheme is empty.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

namespace VasiuICM.WeierstrassCubic

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]

/-- The cleared flex identity gives genuine global three-annihilation. -/
private theorem affineEquationSection_three_eq_origin_of_flex {x y : A}
    (h : W.toAffine.Equation x y)
    (hd : IsUnit (2 * y + W.a₁ * x + W.a₃))
    (hflex : (x + 2 * x + W.a₂) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
        W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
          (2 * y + W.a₁ * x + W.a₃)) :
    affineAlgSection W (affineEquationAlgHom W h) ≫
      projectiveMultiplicationBy W 3 = yOriginSection W := by
  let f := affineEquationAlgHom W h
  let g := affineEquationAlgHom W
    ((WeierstrassCurve.Affine.equation_neg (W' := W.toAffine) x y).mpr h)
  have hdouble : affineAlgSectionPair W f f ≫ projectiveAddition W =
      affineAlgSection W g := by
    apply affineAlgSection_double_tangent W f g
    · simpa only [f, affineEquationAlgHom_X, affineEquationAlgHom_Y] using! hd
    · simpa only [f, g, affineEquationAlgHom_X, affineEquationAlgHom_Y] using! hflex
    · simp only [f, g, affineEquationAlgHom_X, affineEquationAlgHom_Y,
        WeierstrassCurve.Affine.negY]
      ring
  have htwo : affineAlgSection W f ≫ projectiveMultiplicationBy W 2 =
      affineAlgSection W g := by
    change affineAlgSection W f ≫ (projectiveCommGroupScheme W).mulByN (1 + 1) = _
    rw [CommGroupSchemeOver.mulByN_add]
    simp only [CommGroupSchemeOver.mulByN_one]
    change affineAlgSection W f ≫
      (pullback.lift (𝟙 (projectiveScheme W)) (𝟙 (projectiveScheme W)) _ ≫
        projectiveAddition W) = _
    rw [← Category.assoc]
    have hp : affineAlgSection W f ≫
        pullback.lift (𝟙 (projectiveScheme W)) (𝟙 (projectiveScheme W))
          (by simp) = affineAlgSectionPair W f f := by
      apply pullback.hom_ext <;>
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
          Category.comp_id, affineAlgSectionPair]
    rw [hp]
    exact hdouble
  change affineAlgSection W f ≫ (projectiveCommGroupScheme W).mulByN (1 + 2) = _
  rw [CommGroupSchemeOver.mulByN_add]
  simp only [CommGroupSchemeOver.mulByN_one]
  change affineAlgSection W f ≫
    (pullback.lift (𝟙 (projectiveScheme W)) (projectiveMultiplicationBy W 2) _ ≫
      projectiveAddition W) = _
  rw [← Category.assoc]
  have hc : (𝟙 (projectiveScheme W)) ≫ structureMorphism W =
      projectiveMultiplicationBy W 2 ≫ structureMorphism W := by
    rw [Category.id_comp]
    exact (CommGroupSchemeOver.mulByN_comp_hom (projectiveCommGroupScheme W) 2).symm
  have hp : affineAlgSection W f ≫
      pullback.lift (𝟙 (projectiveScheme W)) (projectiveMultiplicationBy W 2) hc =
      affineAlgSectionPair W f g := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.comp_id,
        affineAlgSectionPair]
    · simp only [Category.assoc, pullback.lift_snd, affineAlgSectionPair, htwo]
  rw [hp]
  apply affineAlgSection_add_opposite W f g
  · simp only [f, g, affineEquationAlgHom_X]
  · simp only [f, g, affineEquationAlgHom_X, affineEquationAlgHom_Y,
      WeierstrassCurve.Affine.negY]

end VasiuICM.WeierstrassCubic

namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- The actual first section of the original projective curve. -/
def firstDistinguishedSection : SchemeHomOver
    (𝟙 (Spec (CommRingCat.of (CoordinateRing R)))) (structureMorphism (universalCurve R)) :=
  ⟨affineAlgSection (universalCurve R)
      (affineEquationAlgHom (universalCurve R) (firstLevelPoint_onCurve R)),
    affineAlgSection_over _ _⟩

/-- The actual second section of the original projective curve. -/
def secondDistinguishedSection : SchemeHomOver
    (𝟙 (Spec (CommRingCat.of (CoordinateRing R)))) (structureMorphism (universalCurve R)) :=
  ⟨affineAlgSection (universalCurve R)
      (affineEquationAlgHom (universalCurve R) (secondLevelPoint_onCurve R)),
    affineAlgSection_over _ _⟩

/-- Compatibility with the existing point-to-section map whenever a point is given. -/
theorem affinePointToSection_firstDistinguished
    (h : (universalCurve R).toAffine.Nonsingular 0 0) :
    affinePointToSection (universalCurve R) (.some _ _ h) = firstDistinguishedSection R := rfl

theorem affinePointToSection_secondDistinguished
    (h : (universalCurve R).toAffine.Nonsingular
      (universalCoordinateMarking R).xQ (universalCoordinateMarking R).yQ) :
    affinePointToSection (universalCurve R) (.some _ _ h) = secondDistinguishedSection R := rfl

/-- `[3]P = O` globally on the original group scheme, including nonreduced bases. -/
@[reassoc] theorem firstDistinguishedSection_three :
    (firstDistinguishedSection R).1 ≫ projectiveMultiplicationBy (universalCurve R) 3 =
      yOriginSection (universalCurve R) := by
  apply affineEquationSection_three_eq_origin_of_flex (universalCurve R)
    (firstLevelPoint_onCurve R)
  · exact VasiuFLT.ModularCurve.LevelNormalFormBody.isUnit_psi2_three _
      (universalCurve_three_mul_delta_isUnit R) (firstLevelPoint_onCurve R)
      (firstLevelPoint_psiThree R)
  · simp [universalCurve]

/-- `[3]Q = O` globally on the original group scheme, including nonreduced bases. -/
@[reassoc] theorem secondDistinguishedSection_three :
    (secondDistinguishedSection R).1 ≫ projectiveMultiplicationBy (universalCurve R) 3 =
      yOriginSection (universalCurve R) := by
  apply affineEquationSection_three_eq_origin_of_flex (universalCurve R)
    (secondLevelPoint_onCurve R)
  · exact VasiuFLT.ModularCurve.LevelNormalFormBody.isUnit_psi2_three _
      (universalCurve_three_mul_delta_isUnit R) (secondLevelPoint_onCurve R)
      (secondLevelPoint_psiThree R)
  · simp only [universalCurve]
    rw [a1Coord_formula, a3Coord_formula]
    ring

/-- The first original section lifts to the actual multiplication-by-three kernel. -/
def firstDistinguishedThreeTorsionSection : SchemeHomOver
    (𝟙 (Spec (CommRingCat.of (CoordinateRing R))))
    (projectiveTorsionScheme (universalCurve R) 3).hom :=
  ⟨pullback.lift (firstDistinguishedSection R).1 (𝟙 _)
      (by simpa only [Category.id_comp] using! firstDistinguishedSection_three R),
    pullback.lift_snd _ _ _⟩

/-- The second original section lifts to the actual multiplication-by-three kernel. -/
def secondDistinguishedThreeTorsionSection : SchemeHomOver
    (𝟙 (Spec (CommRingCat.of (CoordinateRing R))))
    (projectiveTorsionScheme (universalCurve R) 3).hom :=
  ⟨pullback.lift (secondDistinguishedSection R).1 (𝟙 _)
      (by simpa only [Category.id_comp] using! secondDistinguishedSection_three R),
    pullback.lift_snd _ _ _⟩

@[simp, reassoc] theorem firstDistinguishedThreeTorsionSection_inclusion :
    (firstDistinguishedThreeTorsionSection R).1 ≫
      projectiveTorsionInclusion (universalCurve R) 3 = (firstDistinguishedSection R).1 :=
  pullback.lift_fst _ _ _

@[simp, reassoc] theorem secondDistinguishedThreeTorsionSection_inclusion :
    (secondDistinguishedThreeTorsionSection R).1 ≫
      projectiveTorsionInclusion (universalCurve R) 3 = (secondDistinguishedSection R).1 :=
  pullback.lift_fst _ _ _

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.firstDistinguishedSection_three
#print axioms VasiuICM.StandardModularIntegralLevelThree.secondDistinguishedSection_three
