import RequestProject.Vasiu.OriginalMarkedClassifierMultiplicationReadback
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Project higher markings through the SAME classifier isomorphism to the
original universal family at the produced coefficient point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

def classifierProjectedSection
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))
      (universalAbelianScheme R0).hom :=
  (universalAbelianScheme R0).toCommGroupSchemeOver.baseChangeProjectSection
    (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))
    (classifierTransportSection R0 M U)

theorem classifierProjected_isDrinfeldBasis (n : ℕ)
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (hb : M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver n (𝟙 _) U V) :
    (universalAbelianScheme R0).toCommGroupSchemeOver.IsDrinfeldBasisOver n
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))
      (classifierProjectedSection R0 M U) (classifierProjectedSection R0 M V) := by
  apply ((universalAbelianScheme R0).toCommGroupSchemeOver.isDrinfeldBasisOver_actualBaseChange_iff
    (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom)) n _ _).mp
  exact (classifierTransport_isDrinfeldBasis_iff R0 M n U V).mpr hb

theorem classifierProjected_nsmul (n : ℕ)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    classifierProjectedSection R0 M
      (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n U) =
    (universalAbelianScheme R0).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ n (classifierProjectedSection R0 M U) := by
  unfold classifierProjectedSection
  rw [classifierTransport_nsmul]
  exact (universalAbelianScheme R0).toCommGroupSchemeOver.baseChangeProjectSection_nsmul _ n _

@[simp] theorem classifierProjected_first :
    (classifierProjectedSection R0 M M.first).val =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) ≫
        (universalIntrinsicFirst R0).val := by
  unfold classifierProjectedSection
  rw [classifierTransport_first]
  change ((universalAbelianScheme R0).toCommGroupSchemeOver.baseChangeProjectSection _
    ((universalAbelianScheme R0).toCommGroupSchemeOver.baseChangeLiftSection _ _)).val = _
  rw [CommGroupSchemeOver.baseChangeProjectSection_lift]
  rfl

@[simp] theorem classifierProjected_second :
    (classifierProjectedSection R0 M M.second).val =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) ≫
        (universalIntrinsicSecond R0).val := by
  unfold classifierProjectedSection
  rw [classifierTransport_second]
  change ((universalAbelianScheme R0).toCommGroupSchemeOver.baseChangeProjectSection _
    ((universalAbelianScheme R0).toCommGroupSchemeOver.baseChangeLiftSection _ _)).val = _
  rw [CommGroupSchemeOver.baseChangeProjectSection_lift]
  rfl

theorem classifierProjected_lower_first (n : ℕ)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (h : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n U = M.first) :
    ((universalAbelianScheme R0).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ n (classifierProjectedSection R0 M U)).val =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) ≫
        (universalIntrinsicFirst R0).val := by
  rw [← classifierProjected_nsmul,h,classifierProjected_first]

theorem classifierProjected_lower_second (n : ℕ)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (h : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n U = M.second) :
    ((universalAbelianScheme R0).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ n (classifierProjectedSection R0 M U)).val =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) ≫
        (universalIntrinsicSecond R0).val := by
  rw [← classifierProjected_nsmul,h,classifierProjected_second]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_isDrinfeldBasis
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_lower_first
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_lower_second
