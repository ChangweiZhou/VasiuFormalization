import RequestProject.Vasiu.OriginalCyclicKernelReindexNativeInput
import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap
import RequestProject.Vasiu.NativeCyclicHigherCoefficientMarkedComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Coefficient comparison for the SAME original finite kernel action and
SAME original outgoing family. The source reindex is proved from the actual
kernel ring map; no model or ordered section alignment is an input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val = d*(3*N))
local instance kernelCoefficientLevelNeZero : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance kernelCoefficientNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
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

def originalCyclicKernelReindexCoefficientGroupIso :
    Grp.mk (G1).overObj ≅
      Grp.mk ((G0).baseChange (Spec.map (CommRingCat.ofHom α))).overObj :=
  nativeCyclicHigherCoefficientGroupIso W α W hc d N hd hu P Q P' Q' hP hQ hb hb'

def originalCyclicKernelReindexCoefficientCarrierIso :
    (L).family.carrier ≅ ((M).baseChange α).family.carrier :=
  nativeCyclicHigherCoefficientCarrierIso W α W hc d N hd hu P Q P' Q' hP hQ hb hb'

theorem originalCyclicKernelReindexCoefficientCarrierIso_marked :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (L).family ((M).baseChange α).family
      (L).first (L).second ((M).baseChange α).first ((M).baseChange α).second
      (originalCyclicKernelReindexCoefficientCarrierIso R hij hthree D C d N hd hj) :=
  nativeCyclicHigherCoefficientCarrierIso_spec W α W hc d N hd hu P Q P' Q' hP hQ hb hb'

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelReindexCoefficientGroupIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelReindexCoefficientCarrierIso_marked
