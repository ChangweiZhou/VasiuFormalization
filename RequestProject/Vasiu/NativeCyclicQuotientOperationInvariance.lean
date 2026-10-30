import RequestProject.Vasiu.NativeTranslationTensorMultiplication
import RequestProject.Vasiu.KernelRelationBinaryInvariant
import RequestProject.Crystalline.GroupSchemeOver

/-! Native operation invariance before descending a group law. The label map
is an actual group homomorphism into sections of the original group scheme,
and q is assumed only invariant under those translations. Multiplication
and inversion compatibility are PRODUCED from the native group laws. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S Q : Scheme} (G : CommGroupSchemeOver S)
variable {I : Type} [Group I]
variable (s : I →* (𝟙_ (Over S) ⟶ G.overObj))

def quotientLabelTranslation (i : I) : G.carrier ⟶ G.carrier :=
  (GrpObj.mulRight (s i)).hom.left

@[reassoc] theorem quotientLabelTranslation_over (i : I) :
    G.quotientLabelTranslation s i ≫ G.hom = G.hom :=
  Over.w (GrpObj.mulRight (s i)).hom

theorem quotientLabelBinaryAction_tensor (i j : I) :
    kernelBinaryAction G.hom (G.quotientLabelTranslation s)
      (G.quotientLabelTranslation_over s) i j =
        ((GrpObj.mulRight (s i)).hom ⊗ₘ (GrpObj.mulRight (s j)).hom).left := by
  apply pullback.hom_ext <;>
    simp only [kernelBinaryAction,pullback.map,pullback.lift_fst,pullback.lift_snd,
      Over.tensorHom_left_fst,Over.tensorHom_left_snd,quotientLabelTranslation] <;> rfl

variable (q : G.carrier ⟶ Q)
variable (hq : ∀ i, G.quotientLabelTranslation s i ≫ q = q)

include hq in
theorem quotientLabel_multiplication_invariant (i j : I) :
    kernelBinaryAction G.hom (G.quotientLabelTranslation s)
      (G.quotientLabelTranslation_over s) i j ≫ (G.mul ≫ q) = G.mul ≫ q := by
  rw [G.quotientLabelBinaryAction_tensor s i j,← Category.assoc]
  have ht := congrArg (fun f : G.overObj ⊗ G.overObj ⟶ G.overObj => f.left)
    (native_mulRight_tensor_mul (s i) (s j))
  change ((GrpObj.mulRight (s i)).hom ⊗ₘ (GrpObj.mulRight (s j)).hom).left ≫ G.mul =
    G.mul ≫ (GrpObj.mulRight (s i*s j)).hom.left at ht
  rw [ht,Category.assoc,← map_mul]
  exact congrArg (G.mul ≫ ·) (hq (i*j))

include hq in
theorem quotientLabel_inverse_invariant (i : I) :
    G.quotientLabelTranslation s i ≫ (G.inv ≫ q) = G.inv ≫ q := by
  have ht := congrArg (fun f : G.overObj ⟶ G.overObj => f.left)
    (native_mulRight_comp_inverse (s i))
  change G.quotientLabelTranslation s i ≫ G.inv =
    G.inv ≫ (GrpObj.mulRight ((s i)⁻¹)).hom.left at ht
  rw [← Category.assoc,ht,Category.assoc,← map_inv]
  exact congrArg (G.inv ≫ ·) (hq i⁻¹)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.quotientLabel_multiplication_invariant
#print axioms VasiuICM.CommGroupSchemeOver.quotientLabel_inverse_invariant
