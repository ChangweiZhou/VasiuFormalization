import RequestProject.Reuse.NilpotentSplitTestProduct
noncomputable section
universe uA uX uY
variable (A : Type uA) [CommRing A]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
example (d e : ℕ)
    (hx : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ d = ⊥)
    (hy : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y)) ^ e = ⊥) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (X × Y))) ^ (d+e) = ⊥ :=
  VasiuNilpotentSplitTest.product_augmentation_pow_eq_bot A X Y d e hx hy
example (z : Unitization A (X × Y)) :
    (VasiuNilpotentSplitTest.productFst A X Y z).snd = z.snd.1 :=
  VasiuNilpotentSplitTest.map_snd A (X × Y) X (NonUnitalAlgHom.fst A X Y) z
example (z : Unitization A (X × Y)) :
    (VasiuNilpotentSplitTest.productSnd A X Y z).snd = z.snd.2 :=
  VasiuNilpotentSplitTest.map_snd A (X × Y) Y (NonUnitalAlgHom.snd A X Y) z
example (z : Unitization A (X × Y))
    (hx : VasiuNilpotentSplitTest.productFst A X Y z = 0)
    (hy : VasiuNilpotentSplitTest.productSnd A X Y z = 0) : z = 0 :=
  VasiuNilpotentSplitTest.product_joint_zero A X Y z hx hy
#print axioms VasiuNilpotentSplitTest.productFst
#print axioms VasiuNilpotentSplitTest.productSnd
#print axioms VasiuNilpotentSplitTest.product_joint_zero
#print axioms VasiuNilpotentSplitTest.augmentation_power_image_le
#print axioms VasiuNilpotentSplitTest.product_augmentation_pow_eq_bot
