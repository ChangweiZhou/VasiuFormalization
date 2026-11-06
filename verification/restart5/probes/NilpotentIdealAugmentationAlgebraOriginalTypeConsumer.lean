import RequestProject.Reuse.NilpotentIdealAugmentationAlgebra
/-! Requires the named draft module to be staged first. -/
namespace VasiuICM.NilpotentIdealAugmentation.Consumer
universe uA uB
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  [Algebra A B] (J : Ideal B)
attribute [local instance] idealScalarTower idealCommutingScalars

-- No extra structure or flatness hypotheses are allowed in this context.
example : NonUnitalCommRing J := inferInstance
example : Module A J := inferInstance
example : IsScalarTower A J J := idealScalarTower A B J
example : SMulCommClass A J J := idealCommutingScalars A B J
example : J →ₙₐ[A] B := inclusion A B J
example : Unitization A J →ₐ[A] B := lift A B J
example (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J)) ^ d = ⊥ :=
  augmentation_pow_eq_bot A B J d hd hJ
example (d : ℕ) (hJ : J ^ d = ⊥) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J)) ^ (d + 1) = ⊥ :=
  augmentation_pow_succ_eq_bot A B J d hJ

-- Literal existing constructor equality and every stored field.
example (d : ℕ) (hJ : J ^ d = ⊥) :
    ofPowEqBot A B J d hJ =
      AugmentationNilAlgebra.of A J
        ⟨d + 1, augmentation_pow_succ_eq_bot A B J d hJ⟩ := rfl
example (d : ℕ) (hJ : J ^ d = ⊥) :
    (ofPowEqBot A B J d hJ).carrier = J := rfl
example (d : ℕ) (hJ : J ^ d = ⊥) :
    (ofPowEqBot A B J d hJ).ringStructure = (inferInstance : NonUnitalCommRing J) := rfl
example (d : ℕ) (hJ : J ^ d = ⊥) :
    (ofPowEqBot A B J d hJ).moduleStructure = (inferInstance : Module A J) := rfl
example (d : ℕ) (hJ : J ^ d = ⊥) :
    (ofPowEqBot A B J d hJ).scalarTower = idealScalarTower A B J := rfl
example (d : ℕ) (hJ : J ^ d = ⊥) :
    (ofPowEqBot A B J d hJ).commutingScalars = idealCommutingScalars A B J := rfl
example (d : ℕ) (hJ : J ^ d = ⊥) :
    (ofPowEqBot A B J d hJ).nilpotent =
      ⟨d + 1, augmentation_pow_succ_eq_bot A B J d hJ⟩ := rfl

-- Read back the actual native multiplication and scalar action in B.
example (d : ℕ) (hJ : J ^ d = ⊥) (x y : ofPowEqBot A B J d hJ) :
    ((x * y : ofPowEqBot A B J d hJ) : B) = (x : B) * (y : B) := rfl
example (d : ℕ) (hJ : J ^ d = ⊥) (a : A) (x : ofPowEqBot A B J d hJ) :
    ((a • x : ofPowEqBot A B J d hJ) : B) = a • (x : B) := rfl
example (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    ofPositivePowEqBot A B J d hd hJ =
      AugmentationNilAlgebra.of A J ⟨d, augmentation_pow_eq_bot A B J d hd hJ⟩ := rfl
-- Every field of the positive-bound constructor, independently of the d+1 wrapper.
example (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    (ofPositivePowEqBot A B J d hd hJ).carrier = J := rfl
example (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    (ofPositivePowEqBot A B J d hd hJ).ringStructure =
      (inferInstance : NonUnitalCommRing J) := rfl
example (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    (ofPositivePowEqBot A B J d hd hJ).moduleStructure =
      (inferInstance : Module A J) := rfl
example (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    (ofPositivePowEqBot A B J d hd hJ).scalarTower = idealScalarTower A B J := rfl
example (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    (ofPositivePowEqBot A B J d hd hJ).commutingScalars =
      idealCommutingScalars A B J := rfl
example (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    (ofPositivePowEqBot A B J d hd hJ).nilpotent =
      ⟨d, augmentation_pow_eq_bot A B J d hd hJ⟩ := rfl

-- Explicitly compare the native restricted-module action, not an assumed action.
example (a : A) (x : J) : ((a • x : J) : B) = a • (x : B) := rfl
example (a : A) (x y : J) : (a • x) * y = a • (x * y) :=
  smul_assoc a x y
example (a : A) (x y : J) : a • (x * y) = x * (a • y) :=
  smul_comm a x y

-- Exact native contexts for the auxiliary maps and their readbacks.
example (x : Unitization A J) :
    lift A B J x = algebraMap A B x.fst + (x.snd : B) := lift_apply A B J x
example (x : J) : lift A B J (x : Unitization A J) = (x : B) := lift_coe A B J x
example : Ideal.map (lift A B J).toRingHom
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J)) ≤ J :=
  map_augmentation_le A B J
example : Set.InjOn (lift A B J).toRingHom
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J) : Set (Unitization A J)) :=
  lift_injOn_augmentation A B J
end VasiuICM.NilpotentIdealAugmentation.Consumer
