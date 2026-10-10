import RequestProject.Vasiu.WeierstrassCubicVariableChangeGroupOrigin
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme
import RequestProject.Crystalline.MultiplicationByN

/-! # The original multiplication morphisms commute with admissible variable changes

The existing multiplication-by-n is retained. Its recursive addition identity,
together with actual origin and addition compatibility, proves the comparison.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.WeierstrassCubic

variable {A : Type u} [CommRing A]
  (W : WeierstrassCurve A) [W.IsElliptic] (v : WeierstrassCurve.VariableChange A)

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

@[reassoc] theorem projectiveMulByN_variableChange (n : ℕ) :
    (projectiveCommGroupScheme (v • W)).mulByN n ≫ projectiveVariableChange W v =
      projectiveVariableChange W v ≫ (projectiveCommGroupScheme W).mulByN n := by
  induction n with
  | zero =>
    rw [CommGroupSchemeOver.mulByN_zero, CommGroupSchemeOver.mulByN_zero]
    change (structureMorphism (v • W) ≫ yOriginSection (v • W)) ≫
      projectiveVariableChange W v =
        projectiveVariableChange W v ≫ structureMorphism W ≫ yOriginSection W
    rw [Category.assoc, projectiveVariableChange_origin_of_addition,
      ← Category.assoc, ← projectiveVariableChange_over, Category.assoc]
  | succ k ih =>
    rw [CommGroupSchemeOver.mulByN_add, CommGroupSchemeOver.mulByN_add,
      Category.assoc]
    change _ ≫ projectiveAddition (v • W) ≫ projectiveVariableChange W v =
      projectiveVariableChange W v ≫ _ ≫ projectiveAddition W
    rw [projectiveAddition_variableChange, ← Category.assoc]
    conv_rhs => rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, projectiveSquareVariableChange_fst,
        projectiveGroupLift_fst, projectiveGroupLift_fst_assoc]
      exact ih
    · simp only [Category.assoc, projectiveSquareVariableChange_snd,
        projectiveGroupLift_snd, projectiveGroupLift_snd_assoc, CommGroupSchemeOver.mulByN_one]
      change 𝟙 (projectiveScheme (v • W)) ≫ projectiveVariableChange W v =
        projectiveVariableChange W v ≫ 𝟙 (projectiveScheme W)
      simp only [Category.id_comp, Category.comp_id]

end VasiuICM.WeierstrassCubic
