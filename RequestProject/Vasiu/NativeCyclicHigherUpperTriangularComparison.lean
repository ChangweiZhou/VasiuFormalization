import RequestProject.Vasiu.NativeCyclicHigherUpperTriangularKernelPowers
import RequestProject.Vasiu.NativeCyclicMutualGeneratorComparisonGroupIso

/-! Actual higher-marked quotient group comparison for a source GL₂ reindex
whose degree residue preserves the first cyclic subgroup. Both full bases and
both kernel containments are produced, not comparison hypotheses. -/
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
local instance higherReindexSourceSeparated : IsSeparated (projectiveCommGroupScheme W).hom := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  change IsSeparated (structureMorphism W)
  infer_instance
local notation "P'" => CommGroupSchemeOver.matrixFirstSection (projectiveCommGroupScheme W) (𝟙 _) P Q A.val
local notation "Q'" => CommGroupSchemeOver.matrixSecondSection (projectiveCommGroupScheme W) (𝟙 _) P Q A.val
local notation "Ar" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_mul_right d (3*N)) (ZMod d)) A

include hd hb in
theorem nativeCyclicHigher_reindexed_basis :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) P' Q' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hn : 2 ≤ d*(3*N) := by nlinarith
  exact hb.matrix (projectiveCommGroupScheme W) hn A

variable (hA : (Units.val (Ar)) 1 0 = 0)

def nativeCyclicHigherReindexGroupIso (hA : (Units.val (Ar)) 1 0 = 0) :
    Grp.mk (nativeCyclicHigherMarkedFamily W d N hd hu P Q hb).family.toCommGroupSchemeOver.overObj ≅
      Grp.mk (nativeCyclicHigherMarkedFamily W d N hd hu P' Q'
        (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A)).family.toCommGroupSchemeOver.overObj :=
  nativeCyclicMutualGeneratorComparisonGroupIso W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    (nativeCyclicHigherKernelFirst W N P) (nativeCyclicHigherKernelSecond W N Q)
    (nativeCyclicHigherKernelFirst W N P') (nativeCyclicHigherKernelSecond W N Q') hd
    (nativeCyclicHigherKernel_basis W d N hd hu P Q hb)
    (nativeCyclicHigherKernel_basis W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A))
    ((Ar).inv 0 0).val ((Units.val (Ar)) 0 0).val
    (nativeCyclicHigher_upperTriangular_kernel_powers W d N hd hu P Q hb A hA).1
    (nativeCyclicHigher_upperTriangular_kernel_powers W d N hd hu P Q hb A hA).2

@[reassoc] theorem nativeCyclicHigherReindexGroupIso_projection
    (hA : (Units.val (Ar)) 1 0 = 0) :
    (nativeCyclicHigherMarkedHom W d N hd hu P Q hb).left ≫
      (nativeCyclicHigherReindexGroupIso W d N hd hu P Q hb A hA).hom.hom.hom.left =
      (nativeCyclicHigherMarkedHom W d N hd hu P' Q'
        (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A)).left :=
  nativeCyclicMutualGeneratorComparisonGroupIso_projection W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    (nativeCyclicHigherKernelFirst W N P) (nativeCyclicHigherKernelSecond W N Q)
    (nativeCyclicHigherKernelFirst W N P') (nativeCyclicHigherKernelSecond W N Q') hd
    (nativeCyclicHigherKernel_basis W d N hd hu P Q hb)
    (nativeCyclicHigherKernel_basis W d N hd hu P' Q'
      (nativeCyclicHigher_reindexed_basis W d N hd P Q hb A))
    ((Ar).inv 0 0).val ((Units.val (Ar)) 0 0).val
    (nativeCyclicHigher_upperTriangular_kernel_powers W d N hd hu P Q hb A hA).1
    (nativeCyclicHigher_upperTriangular_kernel_powers W d N hd hu P Q hb A hA).2

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigher_reindexed_basis
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindexGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherReindexGroupIso_projection
