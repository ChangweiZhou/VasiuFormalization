import RequestProject.Vasiu.OriginalPrescribedStageClassifierReadbacks
import RequestProject.Vasiu.DirectIteratedAbelianBaseChangeOrigin
import RequestProject.Vasiu.DirectIteratedAbelianBaseChangeSection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A classifier point identifies its actual marked family with the pullback
of the original stage. The original ground scalars are unchanged. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance classifierPointStageGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (φ : D.carrier →ₐ[R] T)
variable (hc : Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) =
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageCoefficientMap R D)

def classifierPointStagePullbackIso : M.family.carrier ≅
    ((originalStageMarkedFamily R D).baseChange φ.toRingHom).family.carrier :=
  classifierPullbackIso R M ≪≫ directIteratedCartesianIso (universalAbelianScheme R).hom
    (originalStageCoefficientMap R D) (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) hc

theorem classifierPointStagePullbackIso_marked :
    OriginalMarkedCarrierComparison M.family
      ((originalStageMarkedFamily R D).baseChange φ.toRingHom).family
      M.first M.second ((originalStageMarkedFamily R D).baseChange φ.toRingHom).first
      ((originalStageMarkedFamily R D).baseChange φ.toRingHom).second
      (classifierPointStagePullbackIso R D M φ hc) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [classifierPointStagePullbackIso,Iso.trans_hom,Category.assoc]
    change (classifierPullbackIso R M).hom ≫
      (directIteratedCartesianIso _ _ _ _ _).hom ≫ pullback.snd _ _ = _
    rw [directIteratedCartesianIso_snd]
    exact (classifierPullbackIso_spec R M).1
  · rw [classifierPointStagePullbackIso,Iso.trans_hom,← Category.assoc,
      (classifierPullbackIso_spec R M).2.1]
    exact (universalAbelianScheme R).directIteratedBaseChangeIso_origin
      (originalStageCoefficientMap R D) (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) hc
  · rw [classifierPointStagePullbackIso,Iso.trans_hom,← Category.assoc,
      (classifierPullbackIso_spec R M).2.2.1]
    exact (universalAbelianScheme R).directIteratedBaseChangeIso_liftSection
      (originalStageCoefficientMap R D) (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) hc
      (universalIntrinsicFirst R)
  · rw [classifierPointStagePullbackIso,Iso.trans_hom,← Category.assoc,
      (classifierPullbackIso_spec R M).2.2.2]
    exact (universalAbelianScheme R).directIteratedBaseChangeIso_liftSection
      (originalStageCoefficientMap R D) (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) hc
      (universalIntrinsicSecond R)

theorem classifierPointStagePullbackIso_section
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (hU : (classifierProjectedSection R M U).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ P.val) :
    U.val ≫ (classifierPointStagePullbackIso R D M φ hc).hom =
      ((originalStageMarkedFamily R D).family.localMarkedLiftSection
        (Spec.map (CommRingCat.ofHom φ.toRingHom)) (originalStageIntrinsicSection R D P)).val := by
  rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift,
    classifierPointStagePullbackIso,Iso.trans_hom,← Category.assoc]
  refine directIteratedCartesianIso_section (universalAbelianScheme R).hom
    (originalStageCoefficientMap R D) (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) hc
    (U.val ≫ (classifierPullbackIso R M).hom) ?_
    (originalStageIntrinsicSection R D P).val
    (originalStageIntrinsicSection R D P).property ?_
  · change (U.val ≫ (classifierPullbackIso R M).hom) ≫
      (universalMarkedPullbackObject R (classifierAlgHom R M)).hom = 𝟙 _
    rw [Category.assoc,(classifierPullbackIso_spec R M).1]
    exact U.property
  · simp only [Category.assoc]
    change U.val ≫ (classifierPullbackIso R M).hom ≫
      pullback.fst (universalAbelianScheme R).hom
        (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (originalStageIntrinsicSection R D P).val ≫
          pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D)
    rw [originalStageIntrinsicSection_projection]
    simpa only [classifierProjectedSection_val] using! hU

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPointStagePullbackIso_marked
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPointStagePullbackIso_section
