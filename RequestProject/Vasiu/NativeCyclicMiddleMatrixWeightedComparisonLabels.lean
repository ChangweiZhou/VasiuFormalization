import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedComparison
import RequestProject.Vasiu.NativeCyclicMiddleMatrixFullWeightedImages

/-! Weighted matrix equality identifies both ORDERED higher labels under
the actual comparison; kernel equality alone is not used for this assertion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (h : e*d = e'*d') (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "hu2" => cyclicMiddleMatrix_equalProduct_unit
  (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (hu:=hu)
local notation "hb2" => cyclicMiddleMatrix_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (A:=A) (B:=B) (hb:=hb)
local notation "q2" => cyclicMiddleMatrixCompositeHom R0 W e' d' N he' hd' hu2 A B hb2 C'

variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N)))))
variable (F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N)))))
variable (hred : F.val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = C.val)
variable (hred' : F'.val.map (ZMod.castHom (dvd_mul_left (3*(d'*N)) e') (ZMod (3*(d'*N)))) = C'.val)
variable (hW : (weightedDiagonalTwo e*F.val*weightedDiagonalTwo d).map
    (ZMod.castHom (dvd_of_eq (cyclicMiddleMatrix_level_eq (N := N) h).symm)
      (ZMod (e'*(3*(d'*N))))) = weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d')
local notation "hs" => middleMatrixKernelCoefficientSpan_map_eq_of_weightedMatrix
  e d e' d' N h F F' C.val C'.val hred hred' hW
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))
local notation "K" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C'))
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C

local notation "c" => cyclicMiddleMatrixWeightedComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW
local notation "G" => projectiveCommGroupScheme W
local notation "M" => weightedDiagonalTwo e * F.val * weightedDiagonalTwo d
local notation "M2" => weightedDiagonalTwo e' * F'.val * weightedDiagonalTwo d'
local notation "ht2" => cyclicMiddleMatrixSource_generators_torsion W e' d' N he' A B hb2

theorem cyclicMiddleMatrixWeightedComparisonIso_higher_first :
    (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C).val ≫ (c).hom =
      (cyclicMiddleMatrixHigherFirst R0 W e' d' N he' hd' hu2 A B hb2 C').val := by
  have hcol : (G).matrixFirstSection (𝟙 _) A B M = (G).matrixFirstSection (𝟙 _) A B M2 := by
    rw [(G).matrixFirstSection_reduction (𝟙 _) A B ht2.1 ht2.2
      (dvd_of_eq (cyclicMiddleMatrix_level_eq (N:=N) h).symm) M, hW]
  rw [cyclicMiddleMatrixHigherFirst_eq_fullWeighted_image R0 W e d N he hd hu A B hb C F hred,
    cyclicMiddleMatrixHigherFirst_eq_fullWeighted_image R0 W e' d' N he' hd' hu2 A B hb2 C' F' hred', hcol]
  change (schemeHomOverToOverHom _ ≫ q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ q2).left
  simp only [Over.comp_left, Category.assoc, cyclicMiddleMatrixWeightedComparisonIso_projection]

theorem cyclicMiddleMatrixWeightedComparisonIso_higher_second :
    (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C).val ≫ (c).hom =
      (cyclicMiddleMatrixHigherSecond R0 W e' d' N he' hd' hu2 A B hb2 C').val := by
  have hcol : (G).matrixSecondSection (𝟙 _) A B M = (G).matrixSecondSection (𝟙 _) A B M2 := by
    rw [(G).matrixSecondSection_reduction (𝟙 _) A B ht2.1 ht2.2
      (dvd_of_eq (cyclicMiddleMatrix_level_eq (N:=N) h).symm) M, hW]
  rw [cyclicMiddleMatrixHigherSecond_eq_fullWeighted_image R0 W e d N he hd hu A B hb C F hred,
    cyclicMiddleMatrixHigherSecond_eq_fullWeighted_image R0 W e' d' N he' hd' hu2 A B hb2 C' F' hred', hcol]
  change (schemeHomOverToOverHom _ ≫ q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ q2).left
  simp only [Over.comp_left, Category.assoc, cyclicMiddleMatrixWeightedComparisonIso_projection]

theorem cyclicMiddleMatrixWeightedComparisonIso_marked_first :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).first.val ≫ (c).hom =
      (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C').first.val := by
  have hcol : (G).matrixFirstSection (𝟙 _) A B M = (G).matrixFirstSection (𝟙 _) A B M2 := by
    rw [(G).matrixFirstSection_reduction (𝟙 _) A B ht2.1 ht2.2
      (dvd_of_eq (cyclicMiddleMatrix_level_eq (N:=N) h).symm) M, hW]
  rw [cyclicMiddleMatrixMarkedFirst_eq_fullWeighted_image R0 W e d N he hd hu A B hb C F hred,
    cyclicMiddleMatrixMarkedFirst_eq_fullWeighted_image R0 W e' d' N he' hd' hu2 A B hb2 C' F' hred', hcol]
  change (schemeHomOverToOverHom _ ≫ q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ q2).left
  simp only [Over.comp_left, Category.assoc, cyclicMiddleMatrixWeightedComparisonIso_projection]

theorem cyclicMiddleMatrixWeightedComparisonIso_marked_second :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).second.val ≫ (c).hom =
      (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C').second.val := by
  have hcol : (G).matrixSecondSection (𝟙 _) A B M = (G).matrixSecondSection (𝟙 _) A B M2 := by
    rw [(G).matrixSecondSection_reduction (𝟙 _) A B ht2.1 ht2.2
      (dvd_of_eq (cyclicMiddleMatrix_level_eq (N:=N) h).symm) M, hW]
  rw [cyclicMiddleMatrixMarkedSecond_eq_fullWeighted_image R0 W e d N he hd hu A B hb C F hred,
    cyclicMiddleMatrixMarkedSecond_eq_fullWeighted_image R0 W e' d' N he' hd' hu2 A B hb2 C' F' hred', hcol]
  change (schemeHomOverToOverHom _ ≫ q).left ≫ (c).hom =
    (schemeHomOverToOverHom _ ≫ q2).left
  simp only [Over.comp_left, Category.assoc, cyclicMiddleMatrixWeightedComparisonIso_projection]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonIso_higher_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonIso_higher_second

#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonIso_marked_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonIso_marked_second
