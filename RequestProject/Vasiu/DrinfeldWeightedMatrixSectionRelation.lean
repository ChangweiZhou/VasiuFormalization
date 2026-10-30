import RequestProject.Vasiu.DrinfeldMatrixSectionComposition

/-! The literal row-label identity B D H' = B H D, with D=diag(1,d).
No invertibility of d modulo the source level is required. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.DrinfeldMatrixIndex

def degreeDiagonal {n : ℕ} (d : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
  Matrix.diagonal (fun i => if i = 0 then 1 else (d : ZMod n))

end VasiuICM.DrinfeldMatrixIndex
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)

theorem matrixFirstSection_degreeDiagonal (hn : 2 ≤ n) (d : ℕ) :
    G.matrixFirstSection t P Q (DrinfeldMatrixIndex.degreeDiagonal (n := n) d) = P := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t P Q
    (1 : ZMod n).val (0 : ZMod n).val = P
  simp only [ZMod.val_one'' (by omega : n ≠ 1), ZMod.val_zero,
    RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_zero, RelativeGroupLaw.mul_one]

theorem matrixSecondSection_degreeDiagonal
    (hQ : (schemeHomOverToOverHom Q)^n = 1) (d : ℕ) :
    G.matrixSecondSection t P Q (DrinfeldMatrixIndex.degreeDiagonal (n := n) d) =
      G.toAnthropicRelativeGroupLaw.nsmul t d Q := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom
    (G.toAnthropicRelativeGroupLaw.linCombOver t P Q (0 : ZMod n).val (d : ZMod n).val) =
    schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t d Q)
  rw [G.toAnthropicRelativeGroupLaw_linComb, G.toAnthropicRelativeGroupLaw_nsmul,
    ZMod.val_zero, pow_zero, one_mul, ZMod.val_natCast]
  exact (pow_eq_pow_mod d hQ).symm

theorem weighted_matrix_first_relation
    (hn : 2 ≤ n) (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1)
    (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hAB : DrinfeldMatrixIndex.degreeDiagonal d * B =
      A * DrinfeldMatrixIndex.degreeDiagonal d) :
    G.matrixFirstSection t P (G.toAnthropicRelativeGroupLaw.nsmul t d Q) B =
      G.matrixFirstSection t P Q A := by
  have h := G.matrixFirstSection_comp t P Q hP hQ
    (DrinfeldMatrixIndex.degreeDiagonal d) B
  rw [G.matrixFirstSection_degreeDiagonal t P Q hn d,
    G.matrixSecondSection_degreeDiagonal t P Q hQ d, hAB,
    ← G.matrixFirstSection_comp t P Q hP hQ A (DrinfeldMatrixIndex.degreeDiagonal d),
    G.matrixFirstSection_degreeDiagonal t _ _ hn d] at h
  exact h

theorem matrixSecondSection_pow_eq_one
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    (schemeHomOverToOverHom (G.matrixSecondSection t P Q A))^n = 1 := by
  change (schemeHomOverToOverHom
    (G.toAnthropicRelativeGroupLaw.linCombOver t P Q (A 0 1).val (A 1 1).val))^n = 1
  rw [G.toAnthropicRelativeGroupLaw_linComb, mul_pow]
  have hp : ((schemeHomOverToOverHom P)^(A 0 1).val)^n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hP, one_pow]
  have hq : ((schemeHomOverToOverHom Q)^(A 1 1).val)^n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hQ, one_pow]
  rw [hp, hq, one_mul]

theorem weighted_matrix_second_relation
    (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1)
    (hn : 2 ≤ n) (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hAB : DrinfeldMatrixIndex.degreeDiagonal d * B =
      A * DrinfeldMatrixIndex.degreeDiagonal d) :
    G.matrixSecondSection t P (G.toAnthropicRelativeGroupLaw.nsmul t d Q) B =
      G.toAnthropicRelativeGroupLaw.nsmul t d (G.matrixSecondSection t P Q A) := by
  have h := G.matrixSecondSection_comp t P Q hP hQ
    (DrinfeldMatrixIndex.degreeDiagonal d) B
  rw [G.matrixFirstSection_degreeDiagonal t P Q hn d,
    G.matrixSecondSection_degreeDiagonal t P Q hQ d, hAB,
    ← G.matrixSecondSection_comp t P Q hP hQ A (DrinfeldMatrixIndex.degreeDiagonal d),
    G.matrixSecondSection_degreeDiagonal t _ _
      (G.matrixSecondSection_pow_eq_one t P Q hP hQ A) d] at h
  exact h

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.weighted_matrix_first_relation
#print axioms VasiuICM.CommGroupSchemeOver.weighted_matrix_second_relation
