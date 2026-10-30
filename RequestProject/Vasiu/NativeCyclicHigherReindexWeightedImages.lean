import RequestProject.Vasiu.NativeCyclicHigherUpperTriangularComparison
import RequestProject.Vasiu.NativeCyclicWeightedMatrixComparison

/-! The actual higher quotient comparison carries the D-weighted reindexed
ordered labels to the actual quotient of the reindexed source. All torsion
comes from the original full basis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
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
local notation "P'" => CommGroupSchemeOver.matrixFirstSection (projectiveCommGroupScheme W) (𝟙 _) P Q A.val
local notation "Q'" => CommGroupSchemeOver.matrixSecondSection (projectiveCommGroupScheme W) (𝟙 _) P Q A.val
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver
  (OriginalMarkedFamily.family (nativeCyclicHigherMarkedFamily W d N hd hu P Q hb))
local instance higherWeightedReindexSourceSeparated : IsSeparated (projectiveCommGroupScheme W).hom := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  change IsSeparated (structureMorphism W)
  infer_instance
include hAB

theorem nativeCyclicHigherReindex_weighted_first :
    (CommGroupSchemeOver.matrixFirstSection (H) (𝟙 _)
      (nativeCyclicHigherMarkedFirst W d N hd hu P Q hb)
      (nativeCyclicHigherMarkedSecond W d N hd hu P Q hb) B).val ≫
      (nativeCyclicHigherReindexGroupIso W d N hd hu P Q hb A hA).hom.hom.hom.left =
    (nativeCyclicHigherMarkedFirst W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A)).val := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hn : 2 ≤ d*(3*N) := by nlinarith
  have ht := hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn
  exact (projectiveCommGroupScheme W).cyclicWeighted_matrix_first_comparison (H) _
    (nativeCyclicHigherMarkedHom W d N hd hu P Q hb)
    (nativeCyclicHigherMarkedHom W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A)) _
    (nativeCyclicHigherReindexGroupIso_projection W d N hd hu P Q hb A hA)
    P Q hn ht.1 ht.2 d A.val B hAB

theorem nativeCyclicHigherReindex_weighted_second :
    (CommGroupSchemeOver.matrixSecondSection (H) (𝟙 _)
      (nativeCyclicHigherMarkedFirst W d N hd hu P Q hb)
      (nativeCyclicHigherMarkedSecond W d N hd hu P Q hb) B).val ≫
      (nativeCyclicHigherReindexGroupIso W d N hd hu P Q hb A hA).hom.hom.hom.left =
    (nativeCyclicHigherMarkedSecond W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A)).val := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hn : 2 ≤ d*(3*N) := by nlinarith
  have ht := hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn
  exact (projectiveCommGroupScheme W).cyclicWeighted_matrix_second_comparison (H) _
    (nativeCyclicHigherMarkedHom W d N hd hu P Q hb)
    (nativeCyclicHigherMarkedHom W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A)) _
    (nativeCyclicHigherReindexGroupIso_projection W d N hd hu P Q hb A hA)
    P Q hn ht.1 ht.2 d A.val B hAB

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindex_weighted_first
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindex_weighted_second
