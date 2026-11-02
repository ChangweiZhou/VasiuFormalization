import RequestProject.Vasiu.ActualLocalizedCycleSpec

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedCycleSpecPatchLegs_fullAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance ActualLocalizedCycleSpecPatchLegs_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i)

theorem actualLocalizedStageCycleSpec_first (j : Under i) :
    (actualLocalizedStageCycleSpecIso R i s t u j).hom ≫
      (Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i t u s j)) ≫
       Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i t u j))) =
    Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i s t u j)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s t j)) := by
  have h : (actualLocalizedStageCycleEquiv R i s t u j).toRingHom.comp
      ((actualLocalizedStagePair12ToTriple R i t u s j).comp (actualLocalizedStageProductLeft R i t u j)) = (actualLocalizedStagePair12ToTriple R i s t u j).comp (actualLocalizedStageProductRight R i s t j) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (algebraMap (actualStageRing R i) (actualStageRing R j.right) t))
    apply RingHom.ext
    intro x
    change actualLocalizedStageCycleEquiv R i s t u j
      (actualLocalizedStagePair12ToTriple R i t u s j
        (actualLocalizedStageProductLeft R i t u j (algebraMap _ _ x))) =
      actualLocalizedStagePair12ToTriple R i s t u j
        (actualLocalizedStageProductRight R i s t j (algebraMap _ _ x))
    simp only [actualLocalizedStageProductLeft_numerator, actualLocalizedStageProductRight_numerator,
      actualLocalizedStagePair12ToTriple_numerator, actualLocalizedStagePair13ToTriple_numerator,
      actualLocalizedStageCycleEquiv_numerator]
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i s t u j).toRingHom) ≫ _ = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

theorem actualLocalizedStageCycleSpec_second (j : Under i) :
    (actualLocalizedStageCycleSpecIso R i s t u j).hom ≫
      (Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i t u s j)) ≫
       Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i t u j))) =
    Spec.map (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i s t u j)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s u j)) := by
  have h : (actualLocalizedStageCycleEquiv R i s t u j).toRingHom.comp
      ((actualLocalizedStagePair12ToTriple R i t u s j).comp (actualLocalizedStageProductRight R i t u j)) = (actualLocalizedStagePair13ToTriple R i s t u j).comp (actualLocalizedStageProductRight R i s u j) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (algebraMap (actualStageRing R i) (actualStageRing R j.right) u))
    apply RingHom.ext
    intro x
    change actualLocalizedStageCycleEquiv R i s t u j
      (actualLocalizedStagePair12ToTriple R i t u s j
        (actualLocalizedStageProductRight R i t u j (algebraMap _ _ x))) =
      actualLocalizedStagePair13ToTriple R i s t u j
        (actualLocalizedStageProductRight R i s u j (algebraMap _ _ x))
    simp only [actualLocalizedStageProductLeft_numerator, actualLocalizedStageProductRight_numerator,
      actualLocalizedStagePair12ToTriple_numerator, actualLocalizedStagePair13ToTriple_numerator,
      actualLocalizedStageCycleEquiv_numerator]
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i s t u j).toRingHom) ≫ _ = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

theorem actualLocalizedStageCycleSpec_third (j : Under i) :
    (actualLocalizedStageCycleSpecIso R i s t u j).hom ≫
      (Spec.map (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i t u s j)) ≫
       Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i t s j))) =
    Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i s t u j)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j)) := by
  have h : (actualLocalizedStageCycleEquiv R i s t u j).toRingHom.comp
      ((actualLocalizedStagePair13ToTriple R i t u s j).comp (actualLocalizedStageProductRight R i t s j)) = (actualLocalizedStagePair12ToTriple R i s t u j).comp (actualLocalizedStageProductLeft R i s t j) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (algebraMap (actualStageRing R i) (actualStageRing R j.right) s))
    apply RingHom.ext
    intro x
    change actualLocalizedStageCycleEquiv R i s t u j
      (actualLocalizedStagePair13ToTriple R i t u s j
        (actualLocalizedStageProductRight R i t s j (algebraMap _ _ x))) =
      actualLocalizedStagePair12ToTriple R i s t u j
        (actualLocalizedStageProductLeft R i s t j (algebraMap _ _ x))
    simp only [actualLocalizedStageProductLeft_numerator, actualLocalizedStageProductRight_numerator,
      actualLocalizedStagePair12ToTriple_numerator, actualLocalizedStagePair13ToTriple_numerator,
      actualLocalizedStageCycleEquiv_numerator]
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageCycleEquiv R i s t u j).toRingHom) ≫ _ = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

theorem actualLocalizedFullCycleSpec_first :
    (actualLocalizedFullCycleSpecIso R i s t u).hom ≫
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullPair12ToTriple R i t u s)) ≫
       Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i t u))) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullPair12ToTriple R i s t u)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s t)) := by
  have h : (actualLocalizedFullCycleEquiv R i s t u).toRingHom.comp
      ((actualLocalizedFullPair12ToTriple R i t u s).comp (actualLocalizedFullProductLeft R i t u)) = (actualLocalizedFullPair12ToTriple R i s t u).comp (actualLocalizedFullProductRight R i s t) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t))
    apply RingHom.ext
    intro x
    change actualLocalizedFullCycleEquiv R i s t u
      (actualLocalizedFullPair12ToTriple R i t u s
        (actualLocalizedFullProductLeft R i t u (algebraMap _ _ x))) =
      actualLocalizedFullPair12ToTriple R i s t u
        (actualLocalizedFullProductRight R i s t (algebraMap _ _ x))
    simp only [actualLocalizedFullProductLeft_numerator, actualLocalizedFullProductRight_numerator,
      actualLocalizedFullPair12ToTriple_numerator, actualLocalizedFullPair13ToTriple_numerator,
      actualLocalizedFullCycleEquiv_numerator]
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i s t u).toRingHom) ≫ _ = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

theorem actualLocalizedFullCycleSpec_second :
    (actualLocalizedFullCycleSpecIso R i s t u).hom ≫
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullPair12ToTriple R i t u s)) ≫
       Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i t u))) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullPair13ToTriple R i s t u)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s u)) := by
  have h : (actualLocalizedFullCycleEquiv R i s t u).toRingHom.comp
      ((actualLocalizedFullPair12ToTriple R i t u s).comp (actualLocalizedFullProductRight R i t u)) = (actualLocalizedFullPair13ToTriple R i s t u).comp (actualLocalizedFullProductRight R i s u) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) u))
    apply RingHom.ext
    intro x
    change actualLocalizedFullCycleEquiv R i s t u
      (actualLocalizedFullPair12ToTriple R i t u s
        (actualLocalizedFullProductRight R i t u (algebraMap _ _ x))) =
      actualLocalizedFullPair13ToTriple R i s t u
        (actualLocalizedFullProductRight R i s u (algebraMap _ _ x))
    simp only [actualLocalizedFullProductLeft_numerator, actualLocalizedFullProductRight_numerator,
      actualLocalizedFullPair12ToTriple_numerator, actualLocalizedFullPair13ToTriple_numerator,
      actualLocalizedFullCycleEquiv_numerator]
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i s t u).toRingHom) ≫ _ = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

theorem actualLocalizedFullCycleSpec_third :
    (actualLocalizedFullCycleSpecIso R i s t u).hom ≫
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullPair13ToTriple R i t u s)) ≫
       Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i t s))) =
    Spec.map (CommRingCat.ofHom (actualLocalizedFullPair12ToTriple R i s t u)) ≫
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s t)) := by
  have h : (actualLocalizedFullCycleEquiv R i s t u).toRingHom.comp
      ((actualLocalizedFullPair13ToTriple R i t u s).comp (actualLocalizedFullProductRight R i t s)) = (actualLocalizedFullPair12ToTriple R i s t u).comp (actualLocalizedFullProductLeft R i s t) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s))
    apply RingHom.ext
    intro x
    change actualLocalizedFullCycleEquiv R i s t u
      (actualLocalizedFullPair13ToTriple R i t u s
        (actualLocalizedFullProductRight R i t s (algebraMap _ _ x))) =
      actualLocalizedFullPair12ToTriple R i s t u
        (actualLocalizedFullProductLeft R i s t (algebraMap _ _ x))
    simp only [actualLocalizedFullProductLeft_numerator, actualLocalizedFullProductRight_numerator,
      actualLocalizedFullPair12ToTriple_numerator, actualLocalizedFullPair13ToTriple_numerator,
      actualLocalizedFullCycleEquiv_numerator]
  change Spec.map (CommRingCat.ofHom (actualLocalizedFullCycleEquiv R i s t u).toRingHom) ≫ _ = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

end VasiuICM.StandardModularUniversalProjectiveCurve
