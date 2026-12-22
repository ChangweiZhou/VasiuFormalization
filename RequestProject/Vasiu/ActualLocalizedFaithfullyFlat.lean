import RequestProject.Vasiu.ActualLocalizedLaterFullScalars
import RequestProject.Vasiu.OriginalActualStageSchemeModel
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/- Faithful flatness of the literal localized later-stage
map follows by base change of the actual original faithfully flat map.
Both scalar legs are those of ActualLocalizedLaterFullScalars; no localized
stage acts on the unlocalized full ring. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

private theorem faithfullyFlat_localization_baseChange
    (T E L K : Type*) [CommRing T] [CommRing E] [CommRing L] [CommRing K]
    [Algebra T E] [Algebra T L] [Algebra T K] [Algebra E K] [Algebra L K]
    [IsScalarTower T E K] [IsScalarTower T L K]
    (t : T) [IsLocalization.Away t E]
    [IsLocalization.Away (algebraMap T L t) K] [Module.FaithfullyFlat T L] :
    Module.FaithfullyFlat E K := by
  letI : IsLocalization (Algebra.algebraMapSubmonoid L (Submonoid.powers t)) K := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using!
      (inferInstance : IsLocalization (Submonoid.powers (algebraMap T L t)) K)
  letI : Algebra.IsPushout T L E K :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers t) E L K
  letI : Algebra.IsPushout T E L K := Algebra.IsPushout.symm inferInstance
  letI : Module.FaithfullyFlat E (E ⊗[T] L) := inferInstance
  exact Module.FaithfullyFlat.of_linearEquiv E (E ⊗[T] L)
    (Algebra.IsPushout.equiv T E L K).symm.toLinearEquiv

namespace StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance localizedFFOriginalFullAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R l) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R l
local instance localizedFFOriginalTailAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) (k : Under l) :
    Algebra (actualStageRing R l) (actualStageRing R k.right) := actualStageTailAlgebra R l k
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
  (j : Under i) (k : Under j.right)

theorem actualLocalizedLaterFull_faithfullyFlat :
    letI := actualLocalizedLaterFullAlgebra R i s j k
    Module.FaithfullyFlat (actualLocalizedLaterRing R i s j k) (actualLocalizedFullRing R i s) := by
  letI := actualLocalizedLaterFullAlgebra R i s j k
  letI := actualLocalizedLaterFullBaseAlgebra R i s j k
  letI := actualLocalizedLaterFullBaseTower R i s j k
  letI := actualLocalizedLaterFullLocalizationTower R i s j k
  letI := actualLocalizedLaterFull_rebasedAway R i s j k
  letI : Module.FaithfullyFlat (actualStageRing R k.right)
      (originalPrescribedDrinfeldLimitRing R) :=
    ActualStageAtlas.actualStageGround_faithfullyFlat R k.right
  exact faithfullyFlat_localization_baseChange
    (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k)
    (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)
    (algebraMap (actualStageRing R j.right) (actualStageRing R k.right)
      (actualLocalizedRebasedElement R i s j))

/-- Ring-hom form is about exactly the existing map, not an isomorphic copy. -/
theorem actualLocalizedLaterToFull_faithfullyFlat :
    (actualLocalizedLaterToFull R i s j k).FaithfullyFlat := by
  letI := actualLocalizedLaterFullAlgebra R i s j k
  apply RingHom.faithfullyFlat_algebraMap_iff.mpr
  exact actualLocalizedLaterFull_faithfullyFlat R i s j k

/-- The literal localized projection is fpqc; no replacement base is chosen. -/
theorem actualLocalizedLaterProjection_fpqc :
    Flat (Spec.map (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k))) ∧
    QuasiCompact (Spec.map (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k))) := by
  have h := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k))).mpr
    (actualLocalizedLaterToFull_faithfullyFlat R i s j k)
  exact ⟨h.1,h.2,inferInstance⟩

end StandardModularUniversalProjectiveCurve
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLaterFull_faithfullyFlat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLaterToFull_faithfullyFlat

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLaterProjection_fpqc
