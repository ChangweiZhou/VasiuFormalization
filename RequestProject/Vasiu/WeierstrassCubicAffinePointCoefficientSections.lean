import RequestProject.Vasiu.WeierstrassCubicMultiplicationCoefficient
import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange
import RequestProject.Vasiu.WeierstrassCubicFieldPointAddition
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! # Fibre points as sections of the original group scheme

The actual coefficient pullback preserves the original scheme group law.
Global annihilation consequently controls the order of the coordinate fibre
points. No assumed comparison or field torsion cardinality is used.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open GoodReductionJacobian

namespace VasiuICM.WeierstrassCubic

variable {A F : Type} [CommRing A] [Field F]
  (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* F)

/-- Quotient evaluation commutes with the actual affine coefficient map. -/
private theorem affineEquationAlgHom_coefficient {x y : A}
    (h : W.toAffine.Equation x y) :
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

/-- The fibre point section is the pullback of the same coordinate section. -/
@[reassoc] theorem affineEquationSection_coefficient {x y : A}
    (h : W.toAffine.Equation x y) :
    affineAlgSection (W.map f) (affineEquationAlgHom (W.map f) (h.map f)) ≫
        projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom f) ≫ affineAlgSection W (affineEquationAlgHom W h) := by
  simp only [affineAlgSection, Category.assoc,
    affineChartInclusion_projectiveCoefficientMap]
  rw [← Category.assoc, ← Spec.map_comp]
  conv_rhs => rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (affineEquationAlgHom_coefficient W f h)

/-- A fibre point as a section of the original projective curve over `Spec f`. -/
def affinePointToOriginalSection (P : (W.map f).toAffine.Point) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom f)) (structureMorphism W) :=
  ⟨(affinePointToSection (W.map f) P).1 ≫ projectiveCoefficientMap W f, by
    rw [Category.assoc, projectiveCoefficientMap_over, ← Category.assoc,
      (affinePointToSection (W.map f) P).2, Category.id_comp]⟩

theorem affinePointToOriginalSection_injective :
    Function.Injective (affinePointToOriginalSection W f) := by
  intro P Q h
  apply affinePointToSection_injective (W.map f)
  apply Subtype.ext
  apply (projectiveCoefficient_isPullback W f).hom_ext
  · exact congrArg Subtype.val h
  · exact (affinePointToSection (W.map f) P).2.trans
      (affinePointToSection (W.map f) Q).2.symm

variable [DecidableEq F]

theorem affinePointToOriginalSection_zero :
    affinePointToOriginalSection W f 0 =
      (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.one
        (Spec.map (CommRingCat.ofHom f)) := by
  apply Subtype.ext
  exact yOriginSection_projectiveCoefficientMap W f

/-- The coefficient comparison preserves the original scheme group operation. -/
theorem affinePointToOriginalSection_add (P Q : (W.map f).toAffine.Point) :
    affinePointToOriginalSection W f (P + Q) =
      (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.mul
        (Spec.map (CommRingCat.ofHom f))
        (affinePointToOriginalSection W f P) (affinePointToOriginalSection W f Q) := by
  apply Subtype.ext
  change (affinePointToSection (W.map f) (P + Q)).1 ≫
    projectiveCoefficientMap W f = _
  rw [← affinePointToSection_add]
  change (pullback.lift (affinePointToSection (W.map f) P).1
      (affinePointToSection (W.map f) Q).1
      ((affinePointToSection (W.map f) P).2.trans
        (affinePointToSection (W.map f) Q).2.symm) ≫ projectiveAddition (W.map f)) ≫
      projectiveCoefficientMap W f =
    pullback.lift ((affinePointToSection (W.map f) P).1 ≫ projectiveCoefficientMap W f)
      ((affinePointToSection (W.map f) Q).1 ≫ projectiveCoefficientMap W f)
      ((affinePointToOriginalSection W f P).2.trans
        (affinePointToOriginalSection W f Q).2.symm) ≫
      projectiveAddition W
  rw [Category.assoc, projectiveAddition_coefficient, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, projectiveSquareCoefficientMap_fst,
      pullback.lift_fst_assoc, pullback.lift_fst]
  · simp only [Category.assoc, projectiveSquareCoefficientMap_snd,
      pullback.lift_snd_assoc, pullback.lift_snd]

theorem affinePointToOriginalSection_nsmul (n : ℕ) (P : (W.map f).toAffine.Point) :
    affinePointToOriginalSection W f (n • P) =
      (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul
        (Spec.map (CommRingCat.ofHom f)) n (affinePointToOriginalSection W f P) := by
  induction n with
  | zero => simpa only [zero_nsmul, RelativeGroupLaw.nsmul_zero] using!
      affinePointToOriginalSection_zero W f
  | succ n ih =>
    rw [succ_nsmul, affinePointToOriginalSection_add, ih, RelativeGroupLaw.nsmul_succ]

/-- Global annihilation detects the order of the actual coordinate fibre point.
This uses the already proved relative group law and does not depend on a
separate field torsion model or any torsion-cardinality theorem. -/
theorem affinePoint_nsmul_eq_zero_of_original_section
    (P : (W.map f).toAffine.Point)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) (structureMorphism W))
    (hs : (affinePointToOriginalSection W f P).1 =
      Spec.map (CommRingCat.ofHom f) ≫ s.1)
    (n : ℕ) (hn : s.1 ≫ projectiveMultiplicationBy W n = yOriginSection W) :
    n • P = 0 := by
  let G := projectiveCommGroupScheme W
  let t := Spec.map (CommRingCat.ofHom f)
  apply affinePointToOriginalSection_injective W f
  rw [affinePointToOriginalSection_nsmul, affinePointToOriginalSection_zero]
  apply Subtype.ext
  have hm := congrArg (fun q : Over.mk t ⟶ G.overObj => q.left)
    (G.toAnthropicRelativeGroupLaw_nsmul t n (affinePointToOriginalSection W f P))
  try dsimp only at hm
  rw [G.section_pow_left] at hm
  change (G.toAnthropicRelativeGroupLaw.nsmul t n (affinePointToOriginalSection W f P)).1 =
    (affinePointToOriginalSection W f P).1 ≫ G.mulByN n at hm
  change s.1 ≫ G.mulByN n = G.one at hn
  rw [hm, hs, Category.assoc, hn]
  rfl

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affinePoint_nsmul_eq_zero_of_original_section
