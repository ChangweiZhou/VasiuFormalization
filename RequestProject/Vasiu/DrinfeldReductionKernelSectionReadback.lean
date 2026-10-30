import RequestProject.Vasiu.ModularMatrixSectionReduction

/-! The actual kernel of GL2 reduction fixes the literal lowered markings,
over arbitrary test schemes, including nonreduced ones. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM

def drinfeldReductionKernel {n m : ℕ} (h : n ∣ m) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) :=
  (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod n))).ker

namespace CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
variable {n m : ℕ} [NeZero n] [NeZero m] (hn : 2 ≤ n) (h : n ∣ m)
variable (P Q : SchemeHomOver t G.hom) (d : ℕ)
variable (hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t d P))^n=1)
variable (hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t d Q))^n=1)

include hn hP hQ in
theorem reductionKernel_lower_first (C : drinfeldReductionKernel h) :
    G.toAnthropicRelativeGroupLaw.nsmul t d (G.matrixFirstSection t P Q C.val.val) =
      G.toAnthropicRelativeGroupLaw.nsmul t d P := by
  have hC : Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod n)) C.val = 1 := C.property
  have h0 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => M.val 0 0) hC
  have h1 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => M.val 1 0) hC
  change ZMod.castHom h (ZMod n) (C.val.val 0 0) = 1 at h0
  change ZMod.castHom h (ZMod n) (C.val.val 1 0) = 0 at h1
  change G.toAnthropicRelativeGroupLaw.nsmul t d
    (G.toAnthropicRelativeGroupLaw.linCombOver t P Q (C.val.val 0 0).val (C.val.val 1 0).val) = _
  rw [G.modularColumn_lower_readback t h P Q d hP hQ,h0,h1]
  simp only [ZMod.val_one'' (by omega : n ≠ 1),ZMod.val_zero,
    RelativeGroupLaw.linCombOver,RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero,RelativeGroupLaw.mul_one]

include hn hP hQ in
theorem reductionKernel_lower_second (C : drinfeldReductionKernel h) :
    G.toAnthropicRelativeGroupLaw.nsmul t d (G.matrixSecondSection t P Q C.val.val) =
      G.toAnthropicRelativeGroupLaw.nsmul t d Q := by
  have hC : Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod n)) C.val = 1 := C.property
  have h0 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => M.val 0 1) hC
  have h1 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => M.val 1 1) hC
  change ZMod.castHom h (ZMod n) (C.val.val 0 1) = 0 at h0
  change ZMod.castHom h (ZMod n) (C.val.val 1 1) = 1 at h1
  change G.toAnthropicRelativeGroupLaw.nsmul t d
    (G.toAnthropicRelativeGroupLaw.linCombOver t P Q (C.val.val 0 1).val (C.val.val 1 1).val) = _
  rw [G.modularColumn_lower_readback t h P Q d hP hQ,h0,h1]
  simp only [ZMod.val_one'' (by omega : n ≠ 1),ZMod.val_zero,
    RelativeGroupLaw.linCombOver,RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero,RelativeGroupLaw.one_mul]

end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.CommGroupSchemeOver.reductionKernel_lower_first
#print axioms VasiuICM.CommGroupSchemeOver.reductionKernel_lower_second
