import RequestProject.Reuse.AugmentationNilAlgebraProduct
noncomputable section
open CategoryTheory VasiuICM VasiuICM.AugmentationNilAlgebra
universe uA uX uY
variable (A : Type uA) [CommRing A]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (hx : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ d = ⊥)
  (hy : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y)) ^ d = ⊥)
abbrev BX := AugmentationNilAlgebra.of A X hx
abbrev BY := AugmentationNilAlgebra.of A Y hy
example : AugmentationNilAlgebra.{uA,max uX uY} A := product (BX A X hx) (BY A Y hy)
example : product (BX A X hx) (BY A Y hy) →ₙₐ[A] X := productFst _ _
example : product (BX A X hx) (BY A Y hy) →ₙₐ[A] Y := productSnd _ _
example : X →ₙₐ[A] product (BX A X hx) (BY A Y hy) := productInl (BX A X hx) (BY A Y hy)
example : Y →ₙₐ[A] product (BX A X hx) (BY A Y hy) := productInr (BX A X hx) (BY A Y hy)
example (x y : product (BX A X hx) (BY A Y hy)) :
    x*y = (x.1*y.1,x.2*y.2) := product_mul _ _ x y
example (a : A) (x : product (BX A X hx) (BY A Y hy)) :
    a • x = (a • x.1,a • x.2) := product_smul _ _ a x
example (x : X) : productInl (BX A X hx) (BY A Y hy) x = (x,0) := product_inl_apply (BX A X hx) (BY A Y hy) x
example (y : Y) : productInr (BX A X hx) (BY A Y hy) y = (0,y) := product_inr_apply (BX A X hx) (BY A Y hy) y
example (z : product (BX A X hx) (BY A Y hy)) :
    productFst (BX A X hx) (BY A Y hy) z = z.1 := product_fst_apply _ _ z
example (z : product (BX A X hx) (BY A Y hy)) :
    productSnd (BX A X hx) (BY A Y hy) z = z.2 := product_snd_apply _ _ z
example : (productFst (BX A X hx) (BY A Y hy)).comp (productInl _ _) =
    NonUnitalAlgHom.id A X := product_fst_inl _ _
example : (productSnd (BX A X hx) (BY A Y hy)).comp (productInr _ _) =
    NonUnitalAlgHom.id A Y := product_snd_inr _ _
example : (productFst (BX A X hx) (BY A Y hy)).comp (productInr _ _) = 0 := product_fst_inr _ _
example : (productSnd (BX A X hx) (BY A Y hy)).comp (productInl _ _) = 0 := product_snd_inl _ _
example (z : product (BX A X hx) (BY A Y hy)) :
    productInl (BX A X hx) (BY A Y hy) (productFst _ _ z) +
    productInr (BX A X hx) (BY A Y hy) (productSnd _ _ z) = z := product_split _ _ z
example (z : product (BX A X hx) (BY A Y hy))
    (h1 : productFst (BX A X hx) (BY A Y hy) z = 0)
    (h2 : productSnd (BX A X hx) (BY A Y hy) z = 0) : z = 0 := product_joint_zero _ _ z h1 h2
example : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A
    (product (BX A X hx) (BY A Y hy)))) ^ d = ⊥ := (product _ _).nilpotent
variable (U V : AugmentationNilAlgebra.{uA,uX} A)
example : product U V ⟶ U := categoricalFst U V
example : product U V ⟶ V := categoricalSnd U V
example : U ⟶ product U V := categoricalInl U V
example : V ⟶ product U V := categoricalInr U V
#print axioms VasiuICM.AugmentationNilAlgebra.product
#print axioms VasiuICM.AugmentationNilAlgebra.productFst
#print axioms VasiuICM.AugmentationNilAlgebra.productSnd
#print axioms VasiuICM.AugmentationNilAlgebra.productInl
#print axioms VasiuICM.AugmentationNilAlgebra.productInr
#print axioms VasiuICM.AugmentationNilAlgebra.product_mul
#print axioms VasiuICM.AugmentationNilAlgebra.product_smul
#print axioms VasiuICM.AugmentationNilAlgebra.product_fst_inl
#print axioms VasiuICM.AugmentationNilAlgebra.product_snd_inr
#print axioms VasiuICM.AugmentationNilAlgebra.product_fst_inr
#print axioms VasiuICM.AugmentationNilAlgebra.product_snd_inl
#print axioms VasiuICM.AugmentationNilAlgebra.product_split
#print axioms VasiuICM.AugmentationNilAlgebra.product_joint_zero
#print axioms VasiuICM.AugmentationNilAlgebra.categoricalFst
#print axioms VasiuICM.AugmentationNilAlgebra.categoricalSnd
#print axioms VasiuICM.AugmentationNilAlgebra.categoricalInl
#print axioms VasiuICM.AugmentationNilAlgebra.categoricalInr

example : (product (BX A X hx) (BY A Y hy)).carrier = (X × Y) := rfl
example : (product (BX A X hx) (BY A Y hy)).ringStructure =
    (inferInstance : NonUnitalCommRing (X × Y)) := rfl
example : (product (BX A X hx) (BY A Y hy)).moduleStructure =
    (inferInstance : Module A (X × Y)) := rfl
example : (product (BX A X hx) (BY A Y hy)).scalarTower =
    (inferInstance : IsScalarTower A (X × Y) (X × Y)) := rfl
example : (product (BX A X hx) (BY A Y hy)).commutingScalars =
    (inferInstance : SMulCommClass A (X × Y) (X × Y)) := rfl
example : product (BX A X hx) (BY A Y hy) =
    @AugmentationNilAlgebra.mk A _ (X × Y) inferInstance inferInstance inferInstance
      inferInstance (product (BX A X hx) (BY A Y hy)).nilpotent := rfl
#print axioms VasiuICM.AugmentationNilAlgebra.product_fst_apply
#print axioms VasiuICM.AugmentationNilAlgebra.product_snd_apply
#print axioms VasiuICM.AugmentationNilAlgebra.product_inl_apply
#print axioms VasiuICM.AugmentationNilAlgebra.product_inr_apply
