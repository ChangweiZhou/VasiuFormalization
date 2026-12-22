import RequestProject.Vasiu.OriginalThreeKernelReduction

/-! The literal compatible inverse-limit GROUP of the original finite kernels.
Its elements are actual coherent matrix families. This is not identified with
a compact-open adelic subgroup and carries no asserted full adelic action. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalCompatibleThreeKernelSubgroup :
    Subgroup (∀ i : ThreeDivisibleUnitDrinfeldLevel R, OriginalThreeKernel R i) where
  carrier := {c | ∀ {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j),
    originalThreeKernelReduce R h (c j) = c i}
  one_mem' := by intro i j h; exact map_one _
  mul_mem' := by
    intro a b ha hb i j h
    change originalThreeKernelReduce R h (a j*b j) = a i*b i
    rw [map_mul,ha h,hb h]
  inv_mem' := by
    intro a ha i j h
    change originalThreeKernelReduce R h ((a j)⁻¹) = (a i)⁻¹
    rw [map_inv,ha h]

abbrev OriginalCompatibleThreeKernelGroup := originalCompatibleThreeKernelSubgroup R

def originalCompatibleThreeKernelEval (i : ThreeDivisibleUnitDrinfeldLevel R) :
    OriginalCompatibleThreeKernelGroup R →* OriginalThreeKernel R i where
  toFun c := c.val i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem originalCompatibleThreeKernelEval_compatible
    (c : OriginalCompatibleThreeKernelGroup R) {i j : ThreeDivisibleUnitDrinfeldLevel R}
    (h : i ≤ j) :
    originalThreeKernelReduce R h (originalCompatibleThreeKernelEval R j c) =
      originalCompatibleThreeKernelEval R i c := c.property h

theorem originalCompatibleThreeKernelEval_reduction
    (c : OriginalCompatibleThreeKernelGroup R) {i j : ThreeDivisibleUnitDrinfeldLevel R}
    (h : i ≤ j) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod i.val.val))
      (originalCompatibleThreeKernelEval R j c).val =
        (originalCompatibleThreeKernelEval R i c).val :=
  congrArg Subtype.val (originalCompatibleThreeKernelEval_compatible R c h)

@[ext] theorem originalCompatibleThreeKernel_ext (a b : OriginalCompatibleThreeKernelGroup R)
    (h : ∀ i, originalCompatibleThreeKernelEval R i a = originalCompatibleThreeKernelEval R i b) :
    a = b := Subtype.ext (funext h)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleThreeKernelSubgroup
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleThreeKernelEval_reduction
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleThreeKernel_ext
