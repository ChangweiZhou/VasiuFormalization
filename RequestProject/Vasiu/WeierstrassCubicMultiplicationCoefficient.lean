import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientAddition
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme
import RequestProject.Crystalline.MultiplicationByN

/-! # The original multiplication morphisms commute with coefficient change

The existing multiplication-by-n is retained. Its recursive addition identity,
together with actual origin and addition compatibility, proves the comparison.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.WeierstrassCubic

variable {A B : Type u} [CommRing A] [CommRing B]
  (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B)

@[reassoc] private theorem projectiveGroupLift_fst {T : Scheme.{u}}
    (l r : T ⟶ (projectiveCommGroupScheme W).carrier)
    (h : l ≫ (projectiveCommGroupScheme W).hom = r ≫ (projectiveCommGroupScheme W).hom) :
    pullback.lift l r h ≫ pullback.fst (structureMorphism W) (structureMorphism W) = l :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem projectiveGroupLift_snd {T : Scheme.{u}}
    (l r : T ⟶ (projectiveCommGroupScheme W).carrier)
    (h : l ≫ (projectiveCommGroupScheme W).hom = r ≫ (projectiveCommGroupScheme W).hom) :
    pullback.lift l r h ≫ pullback.snd (structureMorphism W) (structureMorphism W) = r :=
  pullback.lift_snd _ _ _

@[reassoc] theorem projectiveMulByN_coefficient (n : ℕ) :
    (projectiveCommGroupScheme (W.map f)).mulByN n ≫ projectiveCoefficientMap W f =
      projectiveCoefficientMap W f ≫ (projectiveCommGroupScheme W).mulByN n := by
  induction n with
  | zero =>
    rw [CommGroupSchemeOver.mulByN_zero, CommGroupSchemeOver.mulByN_zero]
    change (structureMorphism (W.map f) ≫ yOriginSection (W.map f)) ≫
      projectiveCoefficientMap W f =
        projectiveCoefficientMap W f ≫ structureMorphism W ≫ yOriginSection W
    rw [Category.assoc, yOriginSection_projectiveCoefficientMap,
      ← Category.assoc, ← projectiveCoefficientMap_over, Category.assoc]
  | succ k ih =>
    rw [CommGroupSchemeOver.mulByN_add, CommGroupSchemeOver.mulByN_add,
      Category.assoc]
    change _ ≫ projectiveAddition (W.map f) ≫ projectiveCoefficientMap W f =
      projectiveCoefficientMap W f ≫ _ ≫ projectiveAddition W
    rw [projectiveAddition_coefficient, ← Category.assoc]
    conv_rhs => rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, projectiveSquareCoefficientMap_fst,
        projectiveGroupLift_fst, projectiveGroupLift_fst_assoc]
      exact ih
    · simp only [Category.assoc, projectiveSquareCoefficientMap_snd,
        projectiveGroupLift_snd, projectiveGroupLift_snd_assoc, CommGroupSchemeOver.mulByN_one]
      change 𝟙 (projectiveScheme (W.map f)) ≫ projectiveCoefficientMap W f =
        projectiveCoefficientMap W f ≫ 𝟙 (projectiveScheme W)
      simp only [Category.id_comp, Category.comp_id]

end VasiuICM.WeierstrassCubic
