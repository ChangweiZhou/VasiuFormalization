import RequestProject.Reuse.AugmentationNilAlgebraCategory
import RequestProject.Reuse.NilpotentSplitTestProduct

noncomputable section
open CategoryTheory
namespace VasiuICM.AugmentationNilAlgebra
universe uA uX uY
variable {A : Type uA} [CommRing A]
  (X : AugmentationNilAlgebra.{uA,uX} A)
  (Y : AugmentationNilAlgebra.{uA,uY} A)

/-- The actual componentwise nonunital algebra, with internally derived nilpotence. -/
def product : AugmentationNilAlgebra.{uA,max uX uY} A :=
  AugmentationNilAlgebra.of A (X × Y) (by
    obtain ⟨d, hd⟩ := X.nilpotent
    obtain ⟨e, he⟩ := Y.nilpotent
    exact ⟨d+e, VasiuNilpotentSplitTest.product_augmentation_pow_eq_bot A X Y d e hd he⟩)

def productFst : product X Y →ₙₐ[A] X := NonUnitalAlgHom.fst A X Y
def productSnd : product X Y →ₙₐ[A] Y := NonUnitalAlgHom.snd A X Y
def productInl : X →ₙₐ[A] product X Y := NonUnitalAlgHom.inl A X Y
def productInr : Y →ₙₐ[A] product X Y := NonUnitalAlgHom.inr A X Y

theorem product_mul (x y : product X Y) : x * y = (x.1*y.1, x.2*y.2) := rfl
theorem product_smul (a : A) (x : product X Y) : a • x = (a • x.1, a • x.2) := rfl
theorem product_fst_apply (x : product X Y) : productFst X Y x = x.1 := rfl
theorem product_snd_apply (x : product X Y) : productSnd X Y x = x.2 := rfl
theorem product_inl_apply (x : X) : productInl X Y x = (x, 0) := rfl
theorem product_inr_apply (y : Y) : productInr X Y y = (0, y) := rfl

theorem product_fst_inl : (productFst X Y).comp (productInl X Y) =
    NonUnitalAlgHom.id A X := rfl
theorem product_snd_inr : (productSnd X Y).comp (productInr X Y) =
    NonUnitalAlgHom.id A Y := rfl
theorem product_fst_inr : (productFst X Y).comp (productInr X Y) = 0 := rfl
theorem product_snd_inl : (productSnd X Y).comp (productInl X Y) = 0 := rfl

theorem product_split (z : product X Y) :
    productInl X Y (productFst X Y z) + productInr X Y (productSnd X Y z) = z := by
  change (z.1, 0) + (0, z.2) = z
  exact Prod.ext (add_zero _) (zero_add _)

theorem product_joint_zero (z : product X Y)
    (hx : productFst X Y z = 0) (hy : productSnd X Y z = 0) : z = 0 :=
  Prod.ext hx hy

/-- Within a fixed universe these are literally category morphisms. -/
def categoricalFst (X Y : AugmentationNilAlgebra.{uA,uX} A) :
    product X Y ⟶ X := productFst X Y
def categoricalSnd (X Y : AugmentationNilAlgebra.{uA,uX} A) :
    product X Y ⟶ Y := productSnd X Y
def categoricalInl (X Y : AugmentationNilAlgebra.{uA,uX} A) :
    X ⟶ product X Y := productInl X Y
def categoricalInr (X Y : AugmentationNilAlgebra.{uA,uX} A) :
    Y ⟶ product X Y := productInr X Y
end VasiuICM.AugmentationNilAlgebra
