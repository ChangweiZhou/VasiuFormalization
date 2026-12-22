import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels
import RequestProject.Vasiu.DrinfeldReductionKernelSectionReadback

/-! Literal reduction homomorphisms between the finite mod-three kernels on
the ORIGINAL three-divisible level index. No adelic identification is asserted. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

abbrev OriginalThreeKernel (i : ThreeDivisibleUnitDrinfeldLevel R) :=
  drinfeldReductionKernel i.property

instance originalThreeKernel_finite (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Finite (OriginalThreeKernel R i) := by
  letI : NeZero i.val.val := ⟨by have := i.val.two_le; omega⟩
  infer_instance

def originalThreeKernelReduce {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    OriginalThreeKernel R j →* OriginalThreeKernel R i where
  toFun C := ⟨Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod i.val.val)) C.val,by
    change Matrix.GeneralLinearGroup.map (ZMod.castHom i.property (ZMod 3))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod i.val.val)) C.val) = 1
    have hc : Matrix.GeneralLinearGroup.map (ZMod.castHom j.property (ZMod 3)) C.val = 1 := C.property
    rw [← Matrix.GeneralLinearGroup.map_comp_apply,
      ← Matrix.GeneralLinearGroup.map_comp,ZMod.castHom_comp]
    exact hc⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' A B := by apply Subtype.ext; exact map_mul _ _ _

@[simp] theorem originalThreeKernelReduce_val {i j : ThreeDivisibleUnitDrinfeldLevel R}
    (h : i ≤ j) (C : OriginalThreeKernel R j) :
    (originalThreeKernelReduce R h C).val =
      Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod i.val.val)) C.val := rfl

@[simp] theorem originalThreeKernelReduce_refl (i : ThreeDivisibleUnitDrinfeldLevel R)
    (C : OriginalThreeKernel R i) : originalThreeKernelReduce R (le_refl i) C = C := by
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_refl i.val.val) (ZMod i.val.val)) C.val = C.val
  rw [ZMod.castHom_self,Matrix.GeneralLinearGroup.map_id]
  rfl

theorem originalThreeKernelReduce_comp {i j k : ThreeDivisibleUnitDrinfeldLevel R}
    (hij : i ≤ j) (hjk : j ≤ k) (C : OriginalThreeKernel R k) :
    originalThreeKernelReduce R hij (originalThreeKernelReduce R hjk C) =
      originalThreeKernelReduce R (le_trans hij hjk) C := by
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val.val))
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hjk (ZMod j.val.val)) C.val) =
    Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_trans hij hjk) (ZMod i.val.val)) C.val
  rw [← Matrix.GeneralLinearGroup.map_comp_apply,
    ← Matrix.GeneralLinearGroup.map_comp,ZMod.castHom_comp]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeKernelReduce
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeKernelReduce_refl
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeKernelReduce_comp
