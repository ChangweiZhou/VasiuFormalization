import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedComparisonLabels
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

/-! Genuine weighted comparison preserves the ordered original marking,
therefore its actual classifier and projected higher labels agree. -/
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

local notation "L" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C
local notation "L2" => cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C'
local notation "E" => cyclicMiddleMatrixWeightedComparisonGroupIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW

theorem cyclicMiddleMatrixWeightedComparisonGroupIso_hom_left :
    (E).hom.hom.hom.left = (c).hom := rfl

theorem cyclicMiddleMatrixWeightedComparisonIso_marked :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (L).family (L2).family
      (L).first (L).second (L2).first (L2).second (c) := by
  refine ⟨?_, ?_, cyclicMiddleMatrixWeightedComparisonIso_marked_first R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW,
    cyclicMiddleMatrixWeightedComparisonIso_marked_second R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW⟩
  · rw [← cyclicMiddleMatrixWeightedComparisonGroupIso_hom_left]
    exact (E).hom.hom.hom.w
  · rw [← cyclicMiddleMatrixWeightedComparisonGroupIso_hom_left]
    exact congrArg (fun z => z.left) (IsMonHom.one_hom (E).hom.hom.hom)

include hred hred' hW

theorem cyclicMiddleMatrixWeightedComparison_classifier :
    OriginalMarkedFamily.classifierAlgHom R0 (L) =
      OriginalMarkedFamily.classifierAlgHom R0 (L2) :=
  (OriginalMarkedFamily.classifierAlgHom_eq_iff R0 _ _).2
    ⟨c, cyclicMiddleMatrixWeightedComparisonIso_marked R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW⟩

theorem cyclicMiddleMatrixWeightedComparison_projected_first :
    (OriginalMarkedFamily.classifierProjectedSection R0 (L)
      (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C)).val =
    (OriginalMarkedFamily.classifierProjectedSection R0 (L2)
      (cyclicMiddleMatrixHigherFirst R0 W e' d' N he' hd' hu2 A B hb2 C')).val :=
  OriginalMarkedFamily.classifierProjectedSection_markedIso R0 (L) (L2) (c)
    (cyclicMiddleMatrixWeightedComparisonIso_marked R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW) _ _
    (cyclicMiddleMatrixWeightedComparisonIso_higher_first R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW)

theorem cyclicMiddleMatrixWeightedComparison_projected_second :
    (OriginalMarkedFamily.classifierProjectedSection R0 (L)
      (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C)).val =
    (OriginalMarkedFamily.classifierProjectedSection R0 (L2)
      (cyclicMiddleMatrixHigherSecond R0 W e' d' N he' hd' hu2 A B hb2 C')).val :=
  OriginalMarkedFamily.classifierProjectedSection_markedIso R0 (L) (L2) (c)
    (cyclicMiddleMatrixWeightedComparisonIso_marked R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW) _ _
    (cyclicMiddleMatrixWeightedComparisonIso_higher_second R0 W e d e' d' N he hd he' hd' h hu A B hb C C' F F' hred hred' hW)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparisonIso_marked
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparison_classifier
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparison_projected_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixWeightedComparison_projected_second
