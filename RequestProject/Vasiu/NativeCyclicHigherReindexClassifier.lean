import RequestProject.Vasiu.NativeCyclicHigherReindexMarkedComparison
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

/-! Chosen classifier and projected ordered labels from the actual reindex
marked comparison. No compatibility of chosen classifiers is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic

variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) P Q)
variable (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (d*(3*N))))
variable (B : Matrix (Fin 2) (Fin 2) (ZMod (d*(3*N))))
local notation "Ar" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_mul_right d (3*N)) (ZMod d)) A
variable (hA : (Units.val (Matrix.GeneralLinearGroup.map
    (ZMod.castHom (dvd_mul_right d (3*N)) (ZMod d)) A)) 1 0 = 0)
variable (hAB : DrinfeldMatrixIndex.degreeDiagonal d * B =
  A.val * DrinfeldMatrixIndex.degreeDiagonal d)
variable (hB : B.map (ZMod.castHom (nativeCyclicHigher_three_dvd d N) (ZMod 3)) = 1)
local notation "P'" => CommGroupSchemeOver.matrixFirstSection (projectiveCommGroupScheme W) (𝟙 _) P Q A.val
local notation "Q'" => CommGroupSchemeOver.matrixSecondSection (projectiveCommGroupScheme W) (𝟙 _) P Q A.val
local notation "M" => nativeCyclicHigherMarkedFamily W d N hd hu P Q hb
local notation "L" => nativeCyclicHigherMarkedFamily W d N hd hu P' Q'
  (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A)

local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (M))
include hA hAB hB

theorem nativeCyclicHigherReindex_classifier :
    OriginalMarkedFamily.classifierAlgHom R0 (M) =
      OriginalMarkedFamily.classifierAlgHom R0 (L) :=
  (OriginalMarkedFamily.classifierAlgHom_eq_iff R0 (M) (L)).2
    ⟨nativeCyclicHigherReindexCarrierIso W d N hd hu P Q hb A hA,
      nativeCyclicHigherReindexCarrierIso_marked W d N hd hu P Q hb A B hA hAB hB⟩

theorem nativeCyclicHigherReindex_projected_weighted_first :
    (OriginalMarkedFamily.classifierProjectedSection R0 (M)
      (CommGroupSchemeOver.matrixFirstSection (H) (𝟙 _)
        (nativeCyclicHigherMarkedFirst W d N hd hu P Q hb)
        (nativeCyclicHigherMarkedSecond W d N hd hu P Q hb) B)).val =
    (OriginalMarkedFamily.classifierProjectedSection R0 (L)
      (nativeCyclicHigherMarkedFirst W d N hd hu P' Q'
        (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A))).val :=
  OriginalMarkedFamily.classifierProjectedSection_markedIso R0 (M) (L)
    (nativeCyclicHigherReindexCarrierIso W d N hd hu P Q hb A hA)
    (nativeCyclicHigherReindexCarrierIso_marked W d N hd hu P Q hb A B hA hAB hB)
    _ _ (nativeCyclicHigherReindex_weighted_first W d N hd hu P Q hb A B hA hAB)

theorem nativeCyclicHigherReindex_projected_weighted_second :
    (OriginalMarkedFamily.classifierProjectedSection R0 (M)
      (CommGroupSchemeOver.matrixSecondSection (H) (𝟙 _)
        (nativeCyclicHigherMarkedFirst W d N hd hu P Q hb)
        (nativeCyclicHigherMarkedSecond W d N hd hu P Q hb) B)).val =
    (OriginalMarkedFamily.classifierProjectedSection R0 (L)
      (nativeCyclicHigherMarkedSecond W d N hd hu P' Q'
        (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A))).val :=
  OriginalMarkedFamily.classifierProjectedSection_markedIso R0 (M) (L)
    (nativeCyclicHigherReindexCarrierIso W d N hd hu P Q hb A hA)
    (nativeCyclicHigherReindexCarrierIso_marked W d N hd hu P Q hb A B hA hAB hB)
    _ _ (nativeCyclicHigherReindex_weighted_second W d N hd hu P Q hb A B hA hAB)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindex_classifier
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindex_projected_weighted_first
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindex_projected_weighted_second
