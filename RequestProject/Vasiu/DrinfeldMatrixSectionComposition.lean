import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic

/-! Literal matrix-column identity and composition on the same original
scheme sections. The convention is right multiplication of the marking row. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)

theorem matrixFirstSection_one (hn : 2 ≤ n) :
    G.matrixFirstSection t P Q (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) = P := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t P Q
    (1 : ZMod n).val (0 : ZMod n).val = P
  simp only [ZMod.val_one'' (by omega : n ≠ 1),ZMod.val_zero,
    RelativeGroupLaw.linCombOver,RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero,RelativeGroupLaw.mul_one]

theorem matrixSecondSection_one (hn : 2 ≤ n) :
    G.matrixSecondSection t P Q (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) = Q := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t P Q
    (0 : ZMod n).val (1 : ZMod n).val = Q
  simp only [ZMod.val_one'' (by omega : n ≠ 1),ZMod.val_zero,
    RelativeGroupLaw.linCombOver,RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero,RelativeGroupLaw.one_mul]

variable (hP : (schemeHomOverToOverHom P)^n=1) (hQ : (schemeHomOverToOverHom Q)^n=1)
include hP hQ in
theorem matrixFirstSection_comp (A B : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    G.matrixFirstSection t (G.matrixFirstSection t P Q A)
      (G.matrixSecondSection t P Q A) B = G.matrixFirstSection t P Q (A*B) := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t
    (G.matrixFirstSection t P Q A) (G.matrixSecondSection t P Q A)
    (B 0 0).val (B 1 0).val = _
  rw [G.linComb_matrix_mod t P Q hP hQ A (B 0 0,B 1 0)]
  simp only [matrixFirstSection,DrinfeldMatrixIndex.pairMap,Matrix.mul_apply,Fin.sum_univ_two]

include hP hQ in
theorem matrixSecondSection_comp (A B : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    G.matrixSecondSection t (G.matrixFirstSection t P Q A)
      (G.matrixSecondSection t P Q A) B = G.matrixSecondSection t P Q (A*B) := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t
    (G.matrixFirstSection t P Q A) (G.matrixSecondSection t P Q A)
    (B 0 1).val (B 1 1).val = _
  rw [G.linComb_matrix_mod t P Q hP hQ A (B 0 1,B 1 1)]
  simp only [matrixSecondSection,DrinfeldMatrixIndex.pairMap,Matrix.mul_apply,Fin.sum_univ_two]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_comp
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_comp
