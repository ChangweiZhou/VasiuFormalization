import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtale
import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels
import RequestProject.Vasiu.OriginalCoefficientPolynomialLocalTowers

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "finiteStage_coefficientEtale"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "finiteStageCoefficientLocalMap_algebraMap"

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) [Q.IsPrime]

def finiteStageCoefficientPrime : Ideal (CoordinateRing R) :=
  Q.comap (algebraMap (CoordinateRing R)
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)
instance finiteStageCoefficientPrime_isPrime : (finiteStageCoefficientPrime R i Q).IsPrime := by
  dsimp only [finiteStageCoefficientPrime]
  infer_instance
abbrev FiniteStageCoefficientLocalRing := Localization.AtPrime (finiteStageCoefficientPrime R i Q)

def finiteStageCoefficientLocalMap :
    FiniteStageCoefficientLocalRing R i Q →+* Localization.AtPrime Q :=
  Localization.localRingHom (finiteStageCoefficientPrime R i Q) Q
    (algebraMap (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) rfl
instance finiteStageCoefficientLocalAlgebra :
    Algebra (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) :=
  (finiteStageCoefficientLocalMap R i Q).toAlgebra
instance finiteStageCoefficientLocal_isLocalHom :
    IsLocalHom (finiteStageCoefficientLocalMap R i Q) := by
  dsimp only [finiteStageCoefficientLocalMap]
  infer_instance
instance finiteStageCoefficientLocalTower :
    IsScalarTower (CoordinateRing R) (FiniteStageCoefficientLocalRing R i Q)
      (Localization.AtPrime Q) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap (CoordinateRing R) (Localization.AtPrime Q) x =
      finiteStageCoefficientLocalMap R i Q (algebraMap _ _ x)
    rw [finiteStageCoefficientLocalMap, Localization.localRingHom_to_map]
    exact IsScalarTower.algebraMap_apply (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier (Localization.AtPrime Q) x

theorem finiteStageCoefficientLocalMap_algebraMap (x : CoordinateRing R) :
    finiteStageCoefficientLocalMap R i Q (algebraMap _ _ x) =
      algebraMap (CoordinateRing R) (Localization.AtPrime Q) x :=
  (IsScalarTower.algebraMap_apply (CoordinateRing R)
    (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) x).symm

theorem finiteStage_coefficientEtale :
    Algebra.Etale (CoordinateRing R)
      (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  have he : (algebraMap (CoordinateRing R) D.carrier).Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (D.coefficientSpec_finiteEtale i.property).2
  exact RingHom.etale_algebraMap.mp he
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStage_coefficientEtale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageCoefficientLocalMap_algebraMap
