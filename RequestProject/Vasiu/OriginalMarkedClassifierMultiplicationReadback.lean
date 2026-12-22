import RequestProject.Vasiu.OriginalMarkedClassifierPointedIso
import RequestProject.Vasiu.OriginalPrescribedDrinfeldBasisClassifier

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Higher markings retain their actual lower-three normalization through the
SAME produced classifier isomorphism. No alternate group law is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem classifierTransport_nsmul (n : ℕ)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    classifierTransportSection R0 M
      (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n U) =
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) n (classifierTransportSection R0 M U) := by
  let G := M.family.toCommGroupSchemeOver
  let H := (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).toCommGroupSchemeOver
  have hm := M.family.pointedMorphism_mulByN H (classifierPullbackIso R0 M).hom
    (classifierPullbackIso_spec R0 M).1 (classifierPullbackIso_spec R0 M).2.1 n
  apply Subtype.ext
  change (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n U).val ≫
    (classifierPullbackIso R0 M).hom =
    (H.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n (classifierTransportSection R0 M U)).val
  rw [G.native_nsmul_val,H.native_nsmul_val,Category.assoc,hm]
  simp only [classifierTransportSection,Category.assoc]

theorem classifierTransport_lower_first (n : ℕ)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (h : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n U = M.first) :
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) n (classifierTransportSection R0 M U) =
      universalMarkedPullbackFirst R0 (classifierAlgHom R0 M) := by
  rw [← classifierTransport_nsmul,h,classifierTransport_first]

theorem classifierTransport_lower_second (n : ℕ)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (h : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n U = M.second) :
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) n (classifierTransportSection R0 M U) =
      universalMarkedPullbackSecond R0 (classifierAlgHom R0 M) := by
  rw [← classifierTransport_nsmul,h,classifierTransport_second]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierTransport_nsmul
#print axioms VasiuICM.OriginalMarkedFamily.classifierTransport_lower_first
#print axioms VasiuICM.OriginalMarkedFamily.classifierTransport_lower_second
