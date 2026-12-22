import RequestProject.Vasiu.PointedLowerSectionReadback
import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport
import RequestProject.Vasiu.OriginalMarkedFamilyIsoclass

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual higher-section group comparison descends to the original ordered
three-marking. All lower equations are explicit; no coefficient equality is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable {R : Type} [CommRing R] (M L : OriginalMarkedFamily R)
variable [IsSeparated L.family.hom]
variable (T : Grp.mk M.family.toCommGroupSchemeOver.overObj ≅ Grp.mk L.family.toCommGroupSchemeOver.overObj)
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) M.family.hom)
variable (P' Q' : SchemeHomOver (𝟙 (Spec (.of R))) L.family.hom) (n : ℕ)
variable (hP : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n P=M.first)
variable (hQ : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n Q=M.second)
variable (hP' : L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n P'=L.first)
variable (hQ' : L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n Q'=L.second)
variable (heP : P.val ≫ T.hom.hom.hom.left=P'.val) (heQ : Q.val ≫ T.hom.hom.hom.left=Q'.val)
include hP hQ hP' hQ' heP heQ

theorem nativeGroupIso_higher_marked :
    OriginalMarkedCarrierComparison M.family L.family M.first M.second L.first L.second
      (M.family.toCommGroupSchemeOver.groupObjectIsoCarrier L.family.toCommGroupSchemeOver T) := by
  let e := M.family.toCommGroupSchemeOver.groupObjectIsoCarrier L.family.toCommGroupSchemeOver T
  have ho := M.family.toCommGroupSchemeOver.groupObjectIsoCarrier_over L.family.toCommGroupSchemeOver T
  have hz := M.family.toCommGroupSchemeOver.groupObjectIsoCarrier_origin L.family.toCommGroupSchemeOver T
  refine ⟨ho,hz,?_,?_⟩
  · have h := M.family.pointed_lowerSection_readback L.family.toCommGroupSchemeOver e.hom ho hz
      P M.first P' n hP heP
    rw [hP'] at h
    exact h
  · have h := M.family.pointed_lowerSection_readback L.family.toCommGroupSchemeOver e.hom ho hz
      Q M.second Q' n hQ heQ
    rw [hQ'] at h
    exact h
end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.nativeGroupIso_higher_marked
