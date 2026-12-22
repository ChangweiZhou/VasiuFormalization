import RequestProject.Reuse.AugmentationNilAlgebraCategory
import RequestProject.Reuse.IdealwiseInjectiveNilpotence

/-! An actual ideal as an augmentation-nilpotent algebra.
The ring and module structures below are the native subtype structures. Only
compatibility proofs are provided locally. No ambient injectivity, finiteness,
flatness, coordinate bijection, or formal-group representation is asserted. -/
namespace VasiuICM.NilpotentIdealAugmentation

universe uA uB
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  [Algebra A B] (J : Ideal B)

/-- Compatibility of native ideal multiplication with the restricted A-action. -/
local instance idealScalarTower : IsScalarTower A J J where
  smul_assoc a x y := Subtype.ext <| smul_assoc a (x : B) (y : B)

/-- Compatibility of the same native structures; no multiplication is replaced. -/
local instance idealCommutingScalars : SMulCommClass A J J where
  smul_comm a x y := Subtype.ext <| smul_comm a (x : B) (y : B)

/-- The inclusion of the actual ideal, as a nonunital A-algebra homomorphism. -/
def inclusion : J →ₙₐ[A] B where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

/-- The universal lift is not claimed injective on all of the unitization. -/
def lift : Unitization A J →ₐ[A] B := Unitization.lift (inclusion A B J)

theorem lift_apply (x : Unitization A J) :
    lift A B J x = algebraMap A B x.fst + (x.snd : B) := rfl

@[simp] theorem lift_coe (x : J) :
    lift A B J (x : Unitization A J) = (x : B) := by
  change algebraMap A B 0 + (x : B) = (x : B)
  rw [map_zero, zero_add]

/-- The image inclusion needed for idealwise nilpotence transport. -/
theorem map_augmentation_le :
    Ideal.map (lift A B J).toRingHom
      (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J)) ≤ J := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  obtain ⟨y, rfl⟩ :=
    (VasiuNilpotentSplitTest.augmentation_kernel_coordinates A J x).mp hx
  change lift A B J (y : Unitization A J) ∈ J
  rw [lift_coe]
  exact y.property

/-- Injectivity is asserted only on the augmentation ideal. -/
theorem lift_injOn_augmentation :
    Set.InjOn (lift A B J).toRingHom
      (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J) : Set (Unitization A J)) := by
  intro x hx y hy hxy
  obtain ⟨a, rfl⟩ :=
    (VasiuNilpotentSplitTest.augmentation_kernel_coordinates A J x).mp hx
  obtain ⟨b, rfl⟩ :=
    (VasiuNilpotentSplitTest.augmentation_kernel_coordinates A J y).mp hy
  have hab : (a : B) = (b : B) := by
    change lift A B J (a : Unitization A J) =
      lift A B J (b : Unitization A J) at hxy
    simpa only [lift_coe] using! hxy
  exact congrArg (fun z : J => (z : Unitization A J)) (Subtype.ext hab)

/-- Preserve the supplied positive nilpotence exponent exactly. -/
theorem augmentation_pow_eq_bot (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J)) ^ d = ⊥ :=
  VasiuICM.ideal_pow_eq_bot_of_injOn (Unitization A J) B
    (lift A B J).toRingHom
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J)) J
    (map_augmentation_le A B J) (lift_injOn_augmentation A B J) d hd hJ

/-- An arbitrary supplied exponent gives the safe positive bound d+1. -/
theorem augmentation_pow_succ_eq_bot (d : ℕ) (hJ : J ^ d = ⊥) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J)) ^ (d + 1) = ⊥ :=
  VasiuICM.ideal_pow_succ_eq_bot_of_injOn (Unitization A J) B
    (lift A B J).toRingHom
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A J)) J
    (map_augmentation_le A B J) (lift_injOn_augmentation A B J) d hJ

/-- Existing category constructor, retaining the actual ideal and its native operations. -/
abbrev ofPowEqBot (d : ℕ) (hJ : J ^ d = ⊥) : AugmentationNilAlgebra.{uA,uB} A :=
  AugmentationNilAlgebra.of A J
    ⟨d + 1, augmentation_pow_succ_eq_bot A B J d hJ⟩

/-- Positive-exponent version suitable for truncated polynomial image ideals. -/
abbrev ofPositivePowEqBot (d : ℕ) (hd : 0 < d) (hJ : J ^ d = ⊥) :
    AugmentationNilAlgebra.{uA,uB} A :=
  AugmentationNilAlgebra.of A J
    ⟨d, augmentation_pow_eq_bot A B J d hd hJ⟩

end VasiuICM.NilpotentIdealAugmentation

-- Main named evidence: retained here so named compilation inspects every export.
set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.NilpotentIdealAugmentation.idealScalarTower
#check @VasiuICM.NilpotentIdealAugmentation.idealCommutingScalars
#check @VasiuICM.NilpotentIdealAugmentation.inclusion
#check @VasiuICM.NilpotentIdealAugmentation.lift
#check @VasiuICM.NilpotentIdealAugmentation.lift_apply
#check @VasiuICM.NilpotentIdealAugmentation.lift_coe
#check @VasiuICM.NilpotentIdealAugmentation.map_augmentation_le
#check @VasiuICM.NilpotentIdealAugmentation.lift_injOn_augmentation
#check @VasiuICM.NilpotentIdealAugmentation.augmentation_pow_eq_bot
#check @VasiuICM.NilpotentIdealAugmentation.augmentation_pow_succ_eq_bot
#check @VasiuICM.NilpotentIdealAugmentation.ofPowEqBot
#check @VasiuICM.NilpotentIdealAugmentation.ofPositivePowEqBot
#print axioms VasiuICM.NilpotentIdealAugmentation.idealScalarTower
#print axioms VasiuICM.NilpotentIdealAugmentation.idealCommutingScalars
#print axioms VasiuICM.NilpotentIdealAugmentation.inclusion
#print axioms VasiuICM.NilpotentIdealAugmentation.lift
#print axioms VasiuICM.NilpotentIdealAugmentation.lift_apply
#print axioms VasiuICM.NilpotentIdealAugmentation.lift_coe
#print axioms VasiuICM.NilpotentIdealAugmentation.map_augmentation_le
#print axioms VasiuICM.NilpotentIdealAugmentation.lift_injOn_augmentation
#print axioms VasiuICM.NilpotentIdealAugmentation.augmentation_pow_eq_bot
#print axioms VasiuICM.NilpotentIdealAugmentation.augmentation_pow_succ_eq_bot
#print axioms VasiuICM.NilpotentIdealAugmentation.ofPowEqBot
#print axioms VasiuICM.NilpotentIdealAugmentation.ofPositivePowEqBot
