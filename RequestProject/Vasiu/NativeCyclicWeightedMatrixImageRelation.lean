import RequestProject.Vasiu.DrinfeldWeightedMatrixSectionRelation
import RequestProject.Vasiu.NativeCyclicDegreeImageReadback

/-! Exact weighted native image labels under D H'=H D. The group map is
arbitrary and genuine; no conjugation action or quotient comparison is assumed. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  (f : G.overObj ⟶ H.overObj) [IsMonHom f]
  {n : ℕ} [NeZero n]
  (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)

theorem cyclicImageFirst_matrixFirstSection
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    G.cyclicImageFirst H f (G.matrixFirstSection (𝟙 _) P Q A) =
      H.matrixFirstSection (𝟙 _) (G.cyclicImageFirst H f P)
        (G.cyclicImageFirst H f Q) A := by
  apply (schemeHomOverEquivOverHom (𝟙 _) H.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [matrixFirstSection, cyclicImageFirst,
    schemeHomOverToOverHom_overHomToSchemeHomOver,
    G.toAnthropicRelativeGroupLaw_linComb, H.toAnthropicRelativeGroupLaw_linComb,
    MonObj.mul_comp, MonObj.pow_comp]

theorem cyclicImageFirst_matrixSecondSection
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    G.cyclicImageFirst H f (G.matrixSecondSection (𝟙 _) P Q A) =
      H.matrixSecondSection (𝟙 _) (G.cyclicImageFirst H f P)
        (G.cyclicImageFirst H f Q) A := by
  apply (schemeHomOverEquivOverHom (𝟙 _) H.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [matrixSecondSection, cyclicImageFirst,
    schemeHomOverToOverHom_overHomToSchemeHomOver,
    G.toAnthropicRelativeGroupLaw_linComb, H.toAnthropicRelativeGroupLaw_linComb,
    MonObj.mul_comp, MonObj.pow_comp]

theorem cyclicWeighted_matrix_first_relation
    (hn : 2 ≤ n) (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1)
    (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hAB : DrinfeldMatrixIndex.degreeDiagonal d * B =
      A * DrinfeldMatrixIndex.degreeDiagonal d) :
    H.matrixFirstSection (𝟙 _) (G.cyclicImageFirst H f P)
      (G.cyclicDegreeImageSecond H d f Q) B =
      G.cyclicImageFirst H f (G.matrixFirstSection (𝟙 _) P Q A) := by
  rw [G.cyclicDegreeImageSecond_eq_first_nsmul H d f Q,
    ← G.cyclicImageFirst_matrixFirstSection H f P _ B,
    G.weighted_matrix_first_relation (𝟙 _) P Q hn hP hQ d A B hAB]

theorem cyclicWeighted_matrix_second_relation
    (hn : 2 ≤ n) (hP : (schemeHomOverToOverHom P)^n = 1)
    (hQ : (schemeHomOverToOverHom Q)^n = 1)
    (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hAB : DrinfeldMatrixIndex.degreeDiagonal d * B =
      A * DrinfeldMatrixIndex.degreeDiagonal d) :
    H.matrixSecondSection (𝟙 _) (G.cyclicImageFirst H f P)
      (G.cyclicDegreeImageSecond H d f Q) B =
      G.cyclicDegreeImageSecond H d f (G.matrixSecondSection (𝟙 _) P Q A) := by
  rw [G.cyclicDegreeImageSecond_eq_first_nsmul H d f Q,
    ← G.cyclicImageFirst_matrixSecondSection H f P _ B,
    G.weighted_matrix_second_relation (𝟙 _) P Q hP hQ hn d A B hAB,
    G.cyclicDegreeImageSecond_eq_first_nsmul]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicWeighted_matrix_first_relation
#print axioms VasiuICM.CommGroupSchemeOver.cyclicWeighted_matrix_second_relation
