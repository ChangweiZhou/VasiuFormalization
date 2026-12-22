import RequestProject.Vasiu.ActualLocalizedProductBaseChange
import RequestProject.Vasiu.OriginalActualStageProjectionFpqc

/- Focused construction. The two patch-restriction squares are genuinely cartesian.
Flatness/surjectivity of the product full projection comes from the original tower. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
private theorem cartesianRestriction_of_full
    {X Y U V L S : Scheme}
    (h : X ⟶ Y) (a : X ⟶ U) (b : Y ⟶ V) (c : U ⟶ L) (d : V ⟶ S)
    (e : U ⟶ V) (f : L ⟶ S) (u : X ⟶ L) (v : Y ⟶ S)
    (HF : IsPullback h u v f) (HP : IsPullback e c d f)
    (ha : a ≫ c = u) (hb : b ≫ d = v) (hn : h ≫ b = a ≫ e) :
    IsPullback h a b e := by
  apply IsPullback.of_bot (v₂₁ := c) (v₂₂ := d) _ hn HP
  simpa only [ha, hb] using! HF

namespace StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance twoPatchRestrictionFullAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R a) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R a
local instance twoPatchRestrictionTailAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) (b : Under a) :
    Algebra (actualStageRing R a) (actualStageRing R b.right) := actualStageTailAlgebra R a b
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i) (j : Under i)

/-- Single-patch full square, stated directly on the actual chosen rings. -/
theorem actualLocalizedSingleFull_isPushout (u : actualStageRing R i) :
    IsPushout (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R j.right))
      (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i u j)))
      (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i u)))
      (CommRingCat.ofHom (actualLocalizedStageToFull R i u j)) := by
  let z := algebraMap (actualStageRing R i) (actualStageRing R j.right) u
  let f : actualStageRing R j.right →+* originalPrescribedDrinfeldLimitRing R :=
    algebraMap (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R)
  letI := actualLocalizedFull_rebasedAway R i u j
  letI : IsLocalization ((Submonoid.powers z).map f) (actualLocalizedFullRing R i u) := by
    rw [Submonoid.map_powers]
    infer_instance
  exact CommRingCat.isPushout_of_isLocalization f (actualLocalizedStageToFull R i u j)
    (RingHom.ext (actualLocalizedStageToFull_numerator R i u j)) (Submonoid.powers z)

theorem actualLocalizedSingleFull_isPullback (u : actualStageRing R i) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i u))))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i u j)))
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R j.right)))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i u j)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actualLocalizedSingleFull_isPushout R i j u)

theorem actualLocalizedProductLeft_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s t)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s j))) := by
  have HP := (actualLocalizedSingleFull_isPullback R i j s).flip
  apply cartesianRestriction_of_full _ _ _ _ _ _ _ _ _
    (actualLocalizedProductFull_isPullback R i s t j).flip HP
  · rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact actualLocalizedFullProductLeft_numerator R i s t x
  · rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact actualLocalizedStageProductLeft_numerator R i s t j x
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact actualLocalizedStageProductLeft_full R i s t j

theorem actualLocalizedProductRight_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s t)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s t j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i t j))) := by
  have HP := (actualLocalizedSingleFull_isPullback R i j t).flip
  apply cartesianRestriction_of_full _ _ _ _ _ _ _ _ _
    (actualLocalizedProductFull_isPullback R i s t j).flip HP
  · rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact actualLocalizedFullProductRight_numerator R i s t x
  · rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact actualLocalizedStageProductRight_numerator R i s t j x
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact actualLocalizedStageProductRight_full R i s t j

/-- The literal full-product projection is fpqc; no field or nonempty-patch premise. -/
theorem actualLocalizedProductFullProjection_fpqc :
    Flat (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j))) ∧
        QuasiCompact (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j))) := by
  have H := actualLocalizedProductFull_isPullback R i s t j
  have h := originalPrescribedLimitProjection_fpqc R j.right
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) H h.1,
    MorphismProperty.of_isPullback (P := @Surjective) H h.2.1,
    MorphismProperty.of_isPullback (P := @QuasiCompact) H h.2.2⟩
end StandardModularUniversalProjectiveCurve
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedProductLeft_isPullback
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedProductRight_isPullback
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedProductFullProjection_fpqc
