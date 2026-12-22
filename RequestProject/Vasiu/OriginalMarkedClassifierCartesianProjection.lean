import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection
import RequestProject.Vasiu.MarkedCartesianComparisonUnique
import RequestProject.Vasiu.MarkedCartesianBaseChangeTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual Cartesian and three marking readbacks of the SAME chosen classifier
projection, for later arbitrary coefficient-change comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve WeierstrassCubic
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

def classifierProjection : M.family.carrier ⟶ (universalAbelianScheme R0).carrier :=
  (classifierPullbackIso R0 M).hom ≫
    pullback.fst (universalAbelianScheme R0).hom
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))

theorem classifierProjection_cartesian :
    IsPullback (classifierProjection R0 M) M.family.hom
      (structureMorphism (universalCurve R0))
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom)) := by
  apply (IsPullback.of_hasPullback (universalAbelianScheme R0).hom
    (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))).of_iso'
    (classifierPullbackIso R0 M) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [classifierProjection,Iso.refl_hom,Category.comp_id]
  · simpa only [Iso.refl_hom,Category.comp_id] using! (classifierPullbackIso_spec R0 M).1
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
    rfl
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]

theorem classifierProjection_origin :
    M.family.one ≫ classifierProjection R0 M =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) ≫
        yOriginSection (universalCurve R0) := by
  rw [classifierProjection,← Category.assoc,(classifierPullbackIso_spec R0 M).2.1]
  exact (universalAbelianScheme R0).baseChange_one_comp_fst _

theorem classifierProjection_first :
    M.first.val ≫ classifierProjection R0 M =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) ≫
        (universalMarkedPresentation R0).firstSection := by
  have h := classifierProjected_first R0 M
  rw [classifierProjectedSection_val,universalIntrinsicFirst_val] at h
  exact h

theorem classifierProjection_second :
    M.second.val ≫ classifierProjection R0 M =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) ≫
        (universalMarkedPresentation R0).secondSection := by
  have h := classifierProjected_second R0 M
  rw [classifierProjectedSection_val,universalIntrinsicSecond_val] at h
  exact h

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjection_cartesian
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjection_origin
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjection_first
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjection_second
