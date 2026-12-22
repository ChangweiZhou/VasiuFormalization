import RequestProject.Vasiu.WeierstrassCubicProjectiveVariableChangeAddition
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme
import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge

/-! # Actual origin transport from proved addition compatibility

The image of the original identity is idempotent under the actual represented
group law. Group cancellation identifies it with the original target identity.
This uses no origin-chart conversion and assumes no homomorphism structure.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
local notation "S" => Spec (CommRingCat.of A)
local notation "G" => projectiveCommGroupScheme W

private theorem section_eq_origin_of_double_eq_self
    (P : SchemeHomOver (𝟙 S) (G).hom)
    (h : pullback.lift P.1 P.1 (P.2.trans P.2.symm) ≫ projectiveAddition W = P.1) :
    P.1 = yOriginSection W := by
  have hh : schemeHomOverToOverHom P * schemeHomOverToOverHom P =
      schemeHomOverToOverHom P := by
    apply Over.OverMorphism.ext
    exact h
  have h1 : schemeHomOverToOverHom P = 1 := by
    apply mul_left_cancel (a := schemeHomOverToOverHom P)
    simpa only [mul_one] using! hh
  have ht := congrArg (fun q : Over.mk (𝟙 S) ⟶ (G).overObj => q.left) h1
  change P.1 = (𝟙 S) ≫ yOriginSection W at ht
  simpa only [Category.id_comp] using! ht

variable (v : WeierstrassCurve.VariableChange A)

/-- The actual image of the original origin, as a section of the original group. -/
def variableChangeOriginGroupSection : SchemeHomOver (𝟙 S) (G).hom := by
  change SchemeHomOver (𝟙 S) (structureMorphism W)
  refine ⟨yOriginSection (v • W) ≫ projectiveVariableChange W v, ?_⟩
  rw [Category.assoc, projectiveVariableChange_over, yOriginSection_over]

@[simp] theorem variableChangeOriginGroupSection_val :
    (variableChangeOriginGroupSection W v).1 =
      yOriginSection (v • W) ≫ projectiveVariableChange W v := rfl

private theorem variableChangeOriginGroupSection_double :
    pullback.lift (variableChangeOriginGroupSection W v).1
        (variableChangeOriginGroupSection W v).1
        ((variableChangeOriginGroupSection W v).2.trans
          (variableChangeOriginGroupSection W v).2.symm) ≫ projectiveAddition W =
      (variableChangeOriginGroupSection W v).1 := by
  have hp : pullback.lift (variableChangeOriginGroupSection W v).1
      (variableChangeOriginGroupSection W v).1
      ((variableChangeOriginGroupSection W v).2.trans
        (variableChangeOriginGroupSection W v).2.symm) =
      bothInfinityOriginPair (v • W) ≫ projectiveSquareVariableChange W v := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, variableChangeOriginGroupSection_val]
      change yOriginSection (v • W) ≫ projectiveVariableChange W v =
        (bothInfinityOriginPair (v • W) ≫ projectiveSquareVariableChange W v) ≫
          pullback.fst (structureMorphism W) (structureMorphism W)
      simp only [Category.assoc, projectiveSquareVariableChange_fst,
        bothInfinityOriginPair, pullback.lift_fst_assoc]
    · simp only [pullback.lift_snd, variableChangeOriginGroupSection_val]
      change yOriginSection (v • W) ≫ projectiveVariableChange W v =
        (bothInfinityOriginPair (v • W) ≫ projectiveSquareVariableChange W v) ≫
          pullback.snd (structureMorphism W) (structureMorphism W)
      simp only [Category.assoc, projectiveSquareVariableChange_snd,
        bothInfinityOriginPair, pullback.lift_snd_assoc]
  rw [hp, Category.assoc, ← projectiveAddition_variableChange,
    ← Category.assoc, projectiveAddition_origin]
  rfl

/-- Genuine addition compatibility forces transport of the actual identity section. -/
@[reassoc] theorem projectiveVariableChange_origin_of_addition :
    yOriginSection (v • W) ≫ projectiveVariableChange W v = yOriginSection W :=
  section_eq_origin_of_double_eq_self W (variableChangeOriginGroupSection W v)
    (variableChangeOriginGroupSection_double W v)

end VasiuICM.WeierstrassCubic
