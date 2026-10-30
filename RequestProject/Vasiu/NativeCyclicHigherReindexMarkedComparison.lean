import RequestProject.Vasiu.NativeCyclicHigherReindexWeightedImages
import RequestProject.Vasiu.OriginalMarkedMatrixComparisonLowerThree

/-! The SAME actual higher cyclic quotient comparison is ordered-full-three
marked when the companion matrix is the identity modulo three. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic

theorem nativeCyclicHigher_three_dvd (d N : ℕ) : 3 ∣ d*(3*N) :=
  ⟨d*N, by ring⟩

variable {R : Type} [CommRing R] [IsNoetherianRing R]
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

-- This definition retains the actual group comparison; no classifier is chosen.
def nativeCyclicHigherReindexCarrierIso (hA : (Units.val (Matrix.GeneralLinearGroup.map
    (ZMod.castHom (dvd_mul_right d (3*N)) (ZMod d)) A)) 1 0 = 0) : (M).family.carrier ≅ (L).family.carrier :=
  (M).family.toCommGroupSchemeOver.groupObjectIsoCarrier (L).family.toCommGroupSchemeOver
    (nativeCyclicHigherReindexGroupIso W d N hd hu P Q hb A hA)

include hAB hB in
theorem nativeCyclicHigherReindexCarrierIso_marked :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (M).family (L).family
      (M).first (M).second (L).first (L).second
      (nativeCyclicHigherReindexCarrierIso W d N hd hu P Q hb A hA) := by
  exact OriginalMarkedFamily.nativeGroupIso_matrixHigher_marked (M) (L)
    (nativeCyclicHigherReindexGroupIso W d N hd hu P Q hb A hA)
    (nativeCyclicHigher_three_dvd d N) N
    (nativeCyclicHigherMarkedFirst W d N hd hu P Q hb)
    (nativeCyclicHigherMarkedSecond W d N hd hu P Q hb)
    (nativeCyclicHigherMarkedFirst W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A))
    (nativeCyclicHigherMarkedSecond W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A))
    (nativeCyclicHigherMarked_lower_first W d N hd hu P Q hb)
    (nativeCyclicHigherMarked_lower_second W d N hd hu P Q hb)
    (nativeCyclicHigherMarked_lower_first W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A))
    (nativeCyclicHigherMarked_lower_second W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A)) B hB
    (nativeCyclicHigherReindex_weighted_first W d N hd hu P Q hb A B hA hAB)
    (nativeCyclicHigherReindex_weighted_second W d N hd hu P Q hb A B hA hAB)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindexCarrierIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindexCarrierIso_marked
