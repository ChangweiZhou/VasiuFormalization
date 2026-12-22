import RequestProject.Vasiu.OriginalPrescribedCoefficientAffineLifting
import RequestProject.Vasiu.AffineTestPullbackIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (DR : OriginalPrescribedDrinfeldAlgebra R i) (DS : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val)

local instance originalStageCoefficientPullbackAffine :
    IsAffine (pullback DR.baseMap (Spec.map (CommRingCat.ofHom (coordMap R S)))) := by
  letI : IsAffineHom DR.baseMap := by rw [DR.baseMap_eq_spec]; infer_instance
  exact isAffine_of_isAffineHom
    (pullback.snd DR.baseMap (Spec.map (CommRingCat.ofHom (coordMap R S))))

/-- Both original refinements are constructed independently. Their genuine
basis classifier proves the cartesian comparison; no isPullback input is supplied. -/
def originalPrescribedCoefficientCartesianIso :
    Spec (.of DS.carrier) ≅
      pullback DR.baseMap (Spec.map (CommRingCat.ofHom (coordMap R S))) :=
  affineTestPullbackIso DR.baseMap (Spec.map (CommRingCat.ofHom (coordMap R S)))
    (originalPrescribedCoefficientStageMap R S DR DS hn) DS.baseMap
    (originalPrescribedCoefficientStageMap_spec R S DR DS hn).1
    (fun T _ u t hu => originalPrescribedCoefficient_affine_lifting R S DR DS hn T u t hu)

@[reassoc] theorem originalPrescribedCoefficientCartesianIso_fst :
    (originalPrescribedCoefficientCartesianIso R S DR DS hn).hom ≫
      pullback.fst DR.baseMap (Spec.map (CommRingCat.ofHom (coordMap R S))) =
        originalPrescribedCoefficientStageMap R S DR DS hn :=
  affineTestPullbackIso_hom_fst _ _ _ _ _ _

@[reassoc] theorem originalPrescribedCoefficientCartesianIso_snd :
    (originalPrescribedCoefficientCartesianIso R S DR DS hn).hom ≫
      pullback.snd DR.baseMap (Spec.map (CommRingCat.ofHom (coordMap R S))) = DS.baseMap :=
  affineTestPullbackIso_hom_snd _ _ _ _ _ _

@[reassoc] theorem originalPrescribedCoefficientCartesianIso_first :
    (originalPrescribedCoefficientCartesianIso R S DR DS hn).hom ≫
      pullback.fst DR.baseMap (Spec.map (CommRingCat.ofHom (coordMap R S))) ≫ DR.first.val =
        DS.first.val ≫ originalUniversalCoefficientMap R S := by
  rw [← Category.assoc, originalPrescribedCoefficientCartesianIso_fst]
  exact (originalPrescribedCoefficientStageMap_spec R S DR DS hn).2.1

@[reassoc] theorem originalPrescribedCoefficientCartesianIso_second :
    (originalPrescribedCoefficientCartesianIso R S DR DS hn).hom ≫
      pullback.fst DR.baseMap (Spec.map (CommRingCat.ofHom (coordMap R S))) ≫ DR.second.val =
        DS.second.val ≫ originalUniversalCoefficientMap R S := by
  rw [← Category.assoc, originalPrescribedCoefficientCartesianIso_fst]
  exact (originalPrescribedCoefficientStageMap_spec R S DR DS hn).2.2
end VasiuICM.StandardModularUniversalProjectiveCurve

namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularLevelThreeGenericScheme StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime)
local instance : Algebra (basePrime p hp).localRing ℚ := (localRingToRat p hp).toAlgebra
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)

/-- Concrete original O→ℚ comparison, with independent rational moduli target. -/
def awayOriginalRationalPrescribedCartesianIso :
    Spec (.of (originalPrescribedDrinfeldAlgebra ℚ
      (originalIndexToRational (basePrime p hp).localRing i).val
      (originalIndexToRational (basePrime p hp).localRing i).property).carrier) ≅
    pullback (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).baseMap
      (Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ))) :=
  originalPrescribedCoefficientCartesianIso (basePrime p hp).localRing ℚ
    (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property)
    (originalPrescribedDrinfeldAlgebra ℚ
      (originalIndexToRational (basePrime p hp).localRing i).val
      (originalIndexToRational (basePrime p hp).localRing i).property) rfl
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientCartesianIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientCartesianIso_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientCartesianIso_second
#print axioms VasiuICM.awayOriginalRationalPrescribedCartesianIso
