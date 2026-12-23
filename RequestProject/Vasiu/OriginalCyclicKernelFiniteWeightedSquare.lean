import RequestProject.Vasiu.OriginalCyclicKernelWeightedClassifier
import RequestProject.Vasiu.DrinfeldMatrixSectionMapReadback
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal original finite kernel/outgoing square from the produced native
quotient comparison. Remaining inputs are explicit matrix equations only. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic

private theorem targetLevel_dvd {k : ℕ} (d N : ℕ) (hk : k = 3*N) :
    k ∣ d*(3*N) := ⟨d, by rw [hk]; ring⟩

variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val = d*(3*N))
local instance kernelFiniteWeightedLevelNeZero : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance kernelFiniteWeightedNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance kernelFiniteWeightedGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local notation "W" => originalStageNativeCurve R D
local notation "P" => originalStageNativeFirst R D
local notation "Q" => originalStageNativeSecond R D
local notation "A" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N)))) C.val
local notation "P'" => CommGroupSchemeOver.matrixFirstSection (projectiveCommGroupScheme W) (𝟙 _) P Q (Units.val (A))
local notation "Q'" => CommGroupSchemeOver.matrixSecondSection (projectiveCommGroupScheme W) (𝟙 _) P Q (Units.val (A))
local notation "hu" => originalStageNative_cyclicUpper_isUnit R D d N hj
local notation "hb" => originalStageNative_cyclicUpper_basis R D d N hj
local notation "hb'" => nativeCyclicHigher_reindexed_basis W d N hd P Q hb (A)
local notation "α" => AlgHom.toRingHom (originalReductionKernelRingMap R hij hthree D C)
local notation "hc" => originalStageNativeCurve_kernelReindex R hij hthree D C
local notation "hP" => originalCyclicKernelReindex_nativeFirst R hij hthree D C d N hd hj
local notation "hQ" => originalCyclicKernelReindex_nativeSecond R hij hthree D C d N hd hj
local notation "M" => originalCyclicOutgoingFamily R D d N hd hj
local notation "L" => nativeCyclicHigherMarkedFamily W d N hd hu P' Q' hb'
local notation "G0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (M))
local notation "G1" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (L))

open OriginalMarkedFamily
variable (B : Matrix (Fin 2) (Fin 2) (ZMod (d*(3*N))))
variable (hA : (Units.val (Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_mul_right d (3*N)) (ZMod d))
  (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N)))) C.val))) 1 0 = 0)
variable (hAB : DrinfeldMatrixIndex.degreeDiagonal d * B =
  (Units.val (Matrix.GeneralLinearGroup.map
    (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N)))) C.val)) *
      DrinfeldMatrixIndex.degreeDiagonal d)
variable (hB : B.map (ZMod.castHom (nativeCyclicHigher_three_dvd d N) (ZMod 3)) = 1)
include hA hAB hB

variable {k : UnitDrinfeldLevel R} (hik : i ≤ k)
  (F : OriginalPrescribedDrinfeldAlgebra R k) (Ck : drinfeldReductionKernel hik)
  (hk : k.val = 3*N)

variable (hBk : B.map (ZMod.castHom (targetLevel_dvd d N hk) (ZMod k.val)) = Ck.val.val)
include hBk

theorem originalCyclicKernel_finiteWeighted_square :
    originalReductionKernelMap R hij hthree D C ≫ originalCyclicOutgoingMap R D d N hd hj F hk =
      originalCyclicOutgoingMap R D d N hd hj F hk ≫ originalReductionKernelMap R hik hthree F Ck := by
  letI : NeZero k.val := ⟨by have := k.two_le; omega⟩
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let t := Spec.map (CommRingCat.ofHom (classifierAlgHom R (M)).toRingHom)
  let U := classifierProjectedSection R (M) (originalCyclicOutgoingFirst R D d N hd hj)
  let V := classifierProjectedSection R (M) (originalCyclicOutgoingSecond R D d N hd hj)
  let out := originalCyclicOutgoingMap R D d N hd hj F hk
  let sj := originalReductionKernelMap R hij hthree D C
  let sk := originalReductionKernelMap R hik hthree F Ck
  have hout := originalCyclicOutgoingMap_spec R D d N hd hj F hk
  have hbase : sj ≫ t = t := by
    simpa only [originalReductionKernelRingMap_spec] using!
      originalCyclicKernelWeighted_classifier_fixed R hij hthree D C d N hd hj B hA hAB hB
  have hfirst : sj ≫ U.val = (G.matrixFirstSection t U V B).val := by
    simpa only [originalReductionKernelRingMap_spec] using!
      originalCyclicKernelWeighted_projectedFirst R hij hthree D C d N hd hj B hA hAB hB
  have hsecond : sj ≫ V.val = (G.matrixSecondSection t U V B).val := by
    simpa only [originalReductionKernelRingMap_spec] using!
      originalCyclicKernelWeighted_projectedSecond R hij hthree D C d N hd hj B hA hAB hB
  have hbasis : G.IsDrinfeldBasisOver k.val t U V := by
    rw [hk]
    exact classifierProjected_isDrinfeldBasis R (M) (3*N) _ _
      (nativeCyclicHigherMarked_basis W d N hd hu P Q hb)
  have ht := hbasis.generators_pow_eq_one G t k.two_le
  have hfcol := G.matrixFirst_map_residue_readback F.baseMap t out hout.1 F.first F.second U V
    hout.2.1 hout.2.2 (targetLevel_dvd d N hk) ht.1 ht.2 B Ck.val.val hBk
  have hscol := G.matrixSecond_map_residue_readback F.baseMap t out hout.1 F.first F.second U V
    hout.2.1 hout.2.2 (targetLevel_dvd d N hk) ht.1 ht.2 B Ck.val.val hBk
  have hl0 : (sj ≫ out) ≫ F.baseMap = t := by
    rw [Category.assoc, hout.1]
    exact hbase
  have hr0 : (out ≫ sk) ≫ F.baseMap = t := by
    rw [Category.assoc, originalReductionKernelMap_over]
    exact hout.1
  have hl1 : (sj ≫ out) ≫ F.first.val = (G.matrixFirstSection t U V B).val := by
    rw [Category.assoc, hout.2.1]
    exact hfirst
  have hr1 : (out ≫ sk) ≫ F.first.val = (G.matrixFirstSection t U V B).val := by
    rw [Category.assoc, originalReductionKernelMap_first]
    exact hfcol
  have hl2 : (sj ≫ out) ≫ F.second.val = (G.matrixSecondSection t U V B).val := by
    rw [Category.assoc, hout.2.2]
    exact hsecond
  have hr2 : (out ≫ sk) ≫ F.second.val = (G.matrixSecondSection t U V B).val := by
    rw [Category.assoc, originalReductionKernelMap_second]
    exact hscol
  letI : Algebra (CoordinateRing R) D.carrier := (classifierAlgHom R (M)).toRingHom.toAlgebra
  exact F.points_ext (sj ≫ out) (out ≫ sk) hl0 hr0
    (hl1.trans hr1.symm) (hl2.trans hr2.symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernel_finiteWeighted_square
