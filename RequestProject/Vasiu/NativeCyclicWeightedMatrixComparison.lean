import RequestProject.Vasiu.NativeCyclicWeightedMatrixImageRelation

/-! Weighted matrix labels commute with an actual projection-preserving
comparison. This receiver has no classifier or chosen native model conversion. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G H K : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  (f : G.overObj ⟶ H.overObj) [IsMonHom f]
  (g : G.overObj ⟶ K.overObj)
  (c : H.carrier ⟶ K.carrier) (hc : f.left ≫ c = g.left)
  {n : ℕ} [NeZero n]
  (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
  (hn : 2 ≤ n) (hP : (schemeHomOverToOverHom P)^n = 1)
  (hQ : (schemeHomOverToOverHom Q)^n = 1)
  (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) (ZMod n))
  (hAB : DrinfeldMatrixIndex.degreeDiagonal d * B =
    A * DrinfeldMatrixIndex.degreeDiagonal d)
include hc hn hP hQ hAB

theorem cyclicWeighted_matrix_first_comparison :
    (H.matrixFirstSection (𝟙 _) (G.cyclicImageFirst H f P)
      (G.cyclicDegreeImageSecond H d f Q) B).val ≫ c =
      (G.cyclicImageFirst K g (G.matrixFirstSection (𝟙 _) P Q A)).val := by
  rw [G.cyclicWeighted_matrix_first_relation H f P Q hn hP hQ d A B hAB]
  change (schemeHomOverToOverHom (G.matrixFirstSection (𝟙 _) P Q A) ≫ f).left ≫ c =
    (schemeHomOverToOverHom (G.matrixFirstSection (𝟙 _) P Q A) ≫ g).left
  simp only [Over.comp_left, Category.assoc, hc]

theorem cyclicWeighted_matrix_second_comparison :
    (H.matrixSecondSection (𝟙 _) (G.cyclicImageFirst H f P)
      (G.cyclicDegreeImageSecond H d f Q) B).val ≫ c =
      (G.cyclicDegreeImageSecond K d g (G.matrixSecondSection (𝟙 _) P Q A)).val := by
  rw [G.cyclicWeighted_matrix_second_relation H f P Q hn hP hQ d A B hAB]
  change (((schemeHomOverToOverHom (G.matrixSecondSection (𝟙 _) P Q A))^d) ≫ f).left ≫ c =
    (((schemeHomOverToOverHom (G.matrixSecondSection (𝟙 _) P Q A))^d) ≫ g).left
  simp only [Over.comp_left, Category.assoc, hc]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicWeighted_matrix_first_comparison
#print axioms VasiuICM.CommGroupSchemeOver.cyclicWeighted_matrix_second_comparison
