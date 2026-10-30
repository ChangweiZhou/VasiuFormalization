import RequestProject.Vasiu.DrinfeldMatrixSectionComposition
import RequestProject.Vasiu.UnsignedSwapMatrixConjugation

/-! The ACTUAL unsigned swap matrix exchanges the native ordered columns.
No torsion or symplectic sign convention is substituted. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)

theorem matrixFirstSection_unsignedSwap (hn : 2 ≤ n) :
    G.matrixFirstSection t P Q (unsignedSwapMatrixUnit (ZMod n)).val = Q := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t P Q (0 : ZMod n).val (1 : ZMod n).val = Q
  simp only [ZMod.val_one'' (by omega : n ≠ 1), ZMod.val_zero,
    RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero, RelativeGroupLaw.one_mul]

theorem matrixSecondSection_unsignedSwap (hn : 2 ≤ n) :
    G.matrixSecondSection t P Q (unsignedSwapMatrixUnit (ZMod n)).val = P := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t P Q (1 : ZMod n).val (0 : ZMod n).val = P
  simp only [ZMod.val_one'' (by omega : n ≠ 1), ZMod.val_zero,
    RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero, RelativeGroupLaw.mul_one]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_unsignedSwap
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_unsignedSwap
