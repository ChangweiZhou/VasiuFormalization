import RequestProject.Vasiu.DrinfeldMatrixLowerIdentity
import RequestProject.Vasiu.PointedLowerSectionReadback
import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport
import RequestProject.Vasiu.OriginalMarkedFamilyIsoclass

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A native group comparison preserving matrix-reindexed higher labels is
marked when the actual matrix reduces to the identity at level three.
This is a symbolic receiver; the native application produces all readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.OriginalMarkedFamily
variable {R : Type} [CommRing R] (M L : OriginalMarkedFamily R)
variable (e : Grp.mk (AbelianSchemeCore.toCommGroupSchemeOver M.family).overObj ≅ Grp.mk (AbelianSchemeCore.toCommGroupSchemeOver L.family).overObj)
variable {m : ℕ} [NeZero m] (h3 : 3 ∣ m) (N : ℕ)
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) M.family.hom)
variable (P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) L.family.hom)
variable (hP : (AbelianSchemeCore.toCommGroupSchemeOver M.family).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N P = M.first)
variable (hQ : (AbelianSchemeCore.toCommGroupSchemeOver M.family).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N Q = M.second)
variable (hP' : (AbelianSchemeCore.toCommGroupSchemeOver L.family).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N P' = L.first)
variable (hQ' : (AbelianSchemeCore.toCommGroupSchemeOver L.family).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N Q' = L.second)
variable (B : Matrix (Fin 2) (Fin 2) (ZMod m))
variable (hB : B.map (ZMod.castHom h3 (ZMod 3)) = 1)
variable (heP : ((AbelianSchemeCore.toCommGroupSchemeOver M.family).matrixFirstSection (𝟙 _) P Q B).val ≫ e.hom.hom.hom.left = P'.val)
variable (heQ : ((AbelianSchemeCore.toCommGroupSchemeOver M.family).matrixSecondSection (𝟙 _) P Q B).val ≫ e.hom.hom.hom.left = Q'.val)
include hP hQ hP' hQ' hB heP heQ

theorem nativeGroupIso_matrixHigher_marked :
    AbelianSchemeCore.OriginalMarkedCarrierComparison M.family L.family
      M.first M.second L.first L.second ((AbelianSchemeCore.toCommGroupSchemeOver M.family).groupObjectIsoCarrier (AbelianSchemeCore.toCommGroupSchemeOver L.family) e) := by
  have ht := M.basis.generators_pow_eq_one (AbelianSchemeCore.toCommGroupSchemeOver M.family) (𝟙 _) (by decide : 2 ≤ 3)
  have htP : (schemeHomOverToOverHom ((AbelianSchemeCore.toCommGroupSchemeOver M.family).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N P))^3 = 1 := by
    rw [hP]; exact ht.1
  have htQ : (schemeHomOverToOverHom ((AbelianSchemeCore.toCommGroupSchemeOver M.family).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N Q))^3 = 1 := by
    rw [hQ]; exact ht.2
  have hlP := ((AbelianSchemeCore.toCommGroupSchemeOver M.family).matrixFirstSection_lower_of_reduction_one (𝟙 _) h3 P Q N htP htQ B
    (by decide : 2 ≤ 3) hB).trans hP
  have hlQ := ((AbelianSchemeCore.toCommGroupSchemeOver M.family).matrixSecondSection_lower_of_reduction_one (𝟙 _) h3 P Q N htP htQ B
    (by decide : 2 ≤ 3) hB).trans hQ
  have ho := (AbelianSchemeCore.toCommGroupSchemeOver M.family).groupObjectIsoCarrier_over (AbelianSchemeCore.toCommGroupSchemeOver L.family) e
  have hz := (AbelianSchemeCore.toCommGroupSchemeOver M.family).groupObjectIsoCarrier_origin (AbelianSchemeCore.toCommGroupSchemeOver L.family) e
  refine ⟨ho, hz, ?_, ?_⟩
  · have h := M.family.pointed_lowerSection_readback (AbelianSchemeCore.toCommGroupSchemeOver L.family) _ ho hz
      ((AbelianSchemeCore.toCommGroupSchemeOver M.family).matrixFirstSection (𝟙 _) P Q B) M.first P' N hlP heP
    rw [hP'] at h
    exact h
  · have h := M.family.pointed_lowerSection_readback (AbelianSchemeCore.toCommGroupSchemeOver L.family) _ ho hz
      ((AbelianSchemeCore.toCommGroupSchemeOver M.family).matrixSecondSection (𝟙 _) P Q B) M.second Q' N hlQ heQ
    rw [hQ'] at h
    exact h

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.nativeGroupIso_matrixHigher_marked
