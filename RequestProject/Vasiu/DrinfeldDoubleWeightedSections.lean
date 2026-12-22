import RequestProject.Vasiu.DrinfeldWeightedMatrixSectionRelation
import RequestProject.Vasiu.WeightedDiagonalTwoMatrixRelation
import RequestProject.Vasiu.DrinfeldMatrixLowerReduction

/-! Exact ordered columns of D_e F D_d on the original sections.
No unit or scalar cancellation hypothesis is needed. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM

theorem weightedDiagonalTwo_eq_degreeDiagonal {n : ℕ} (d : ℕ) :
    (weightedDiagonalTwo d : Matrix (Fin 2) (Fin 2) (ZMod n)) =
      DrinfeldMatrixIndex.degreeDiagonal d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weightedDiagonalTwo, DrinfeldMatrixIndex.degreeDiagonal]

namespace CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)
  (hn : 2 ≤ n) (hP : (schemeHomOverToOverHom P)^n=1)
  (hQ : (schemeHomOverToOverHom Q)^n=1)

include hn hP hQ in
theorem matrixFirstSection_doubleWeighted (e d : ℕ)
    (F : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    G.matrixFirstSection t P Q (weightedDiagonalTwo e * F * weightedDiagonalTwo d) =
      G.matrixFirstSection t P (G.toAnthropicRelativeGroupLaw.nsmul t e Q) F := by
  rw [weightedDiagonalTwo_eq_degreeDiagonal, weightedDiagonalTwo_eq_degreeDiagonal,
    ← G.matrixFirstSection_comp t P Q hP hQ,
    G.matrixFirstSection_degreeDiagonal t _ _ hn d,
    ← G.matrixFirstSection_comp t P Q hP hQ,
    G.matrixFirstSection_degreeDiagonal t P Q hn e,
    G.matrixSecondSection_degreeDiagonal t P Q hQ e]

include hn hP hQ in
theorem matrixSecondSection_doubleWeighted (e d : ℕ)
    (F : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    G.matrixSecondSection t P Q (weightedDiagonalTwo e * F * weightedDiagonalTwo d) =
      G.toAnthropicRelativeGroupLaw.nsmul t d
        (G.matrixSecondSection t P (G.toAnthropicRelativeGroupLaw.nsmul t e Q) F) := by
  rw [weightedDiagonalTwo_eq_degreeDiagonal, weightedDiagonalTwo_eq_degreeDiagonal,
    ← G.matrixSecondSection_comp t P Q hP hQ,
    G.matrixSecondSection_degreeDiagonal t _ _
      (G.matrixSecondSection_pow_eq_one t P Q hP hQ _) d,
    ← G.matrixSecondSection_comp t P Q hP hQ,
    G.matrixFirstSection_degreeDiagonal t P Q hn e,
    G.matrixSecondSection_degreeDiagonal t P Q hQ e]

include hP hQ in
theorem matrixFirstSection_reduction {m : ℕ} [NeZero m] (h : n ∣ m)
    (F : Matrix (Fin 2) (Fin 2) (ZMod m)) :
    G.matrixFirstSection t P Q F =
      G.matrixFirstSection t P Q (F.map (ZMod.castHom h (ZMod n))) := by
  have hp : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t 1 P))^n=1 := by
    simpa only [RelativeGroupLaw.nsmul_one_apply] using! hP
  have hq : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t 1 Q))^n=1 := by
    simpa only [RelativeGroupLaw.nsmul_one_apply] using! hQ
  simpa only [RelativeGroupLaw.nsmul_one_apply] using!
    G.matrixFirstSection_lower_reduction t h P Q 1 hp hq F

include hP hQ in
theorem matrixSecondSection_reduction {m : ℕ} [NeZero m] (h : n ∣ m)
    (F : Matrix (Fin 2) (Fin 2) (ZMod m)) :
    G.matrixSecondSection t P Q F =
      G.matrixSecondSection t P Q (F.map (ZMod.castHom h (ZMod n))) := by
  have hp : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t 1 P))^n=1 := by
    simpa only [RelativeGroupLaw.nsmul_one_apply] using! hP
  have hq : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t 1 Q))^n=1 := by
    simpa only [RelativeGroupLaw.nsmul_one_apply] using! hQ
  simpa only [RelativeGroupLaw.nsmul_one_apply] using!
    G.matrixSecondSection_lower_reduction t h P Q 1 hp hq F
end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_doubleWeighted
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_doubleWeighted
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_reduction
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_reduction
