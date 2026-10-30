import RequestProject.Vasiu.AwayCompactOpenOriginalQuotientBaseGeometry
import RequestProject.Vasiu.OriginalLevelThreeCoefficientSmooth
import RequestProject.Vasiu.ModularPrimeBaseResidueCharacteristic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Actual arithmetic smoothness of the selected finite quotient for U≤K(3).
The unit of 3 is produced from p≥5 in the original base ring. No smoothness of
the inverse limit or action outside K(3) is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

include hp5 in
theorem originalArithmeticCoefficientSpec_smooth :
    Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing))))) := by
  have h3 : IsUnit (3 : (basePrime p hp).localRing) :=
    modularBase_natCast_isUnit p hp 3 (by omega) (by omega)
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (originalCoordinateRing_smooth _ h3))

local instance compactOpenArithmeticSmoothTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
variable (U : FiniteLevel.CompactOpenSubgroup
  (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (hU : U.toSubgroup ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)

def awayCompactOpenOriginalQuotientStructureMorphism :
    awayCompactOpenOriginalQuotientScheme p hp hp5 U hU ⟶
      Spec (CommRingCat.of ((basePrime p hp).localRing)) :=
  awayCompactOpenOriginalQuotientBase p hp hp5 U hU ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing))))

theorem awayCompactOpenOriginalQuotientStructureMorphism_smooth :
    Smooth (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U hU) := by
  letI : Etale (awayCompactOpenOriginalQuotientBase p hp hp5 U hU) :=
    (awayCompactOpenOriginalQuotientBase_finiteEtale_surjective p hp hp5 U hU).2.1
  letI : Smooth (Spec.map (CommRingCat.ofHom
    (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing))))) :=
      originalArithmeticCoefficientSpec_smooth p hp hp5
  unfold awayCompactOpenOriginalQuotientStructureMorphism
  infer_instance

@[reassoc] theorem awayCompactOpenOriginalLimitQuotientMap_structureMorphism :
    awayCompactOpenOriginalLimitQuotientMap p hp hp5 U hU ≫
      awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 U hU =
        originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing)))) := by
  unfold awayCompactOpenOriginalQuotientStructureMorphism
  rw [← Category.assoc,awayCompactOpenOriginalLimitQuotientMap_base]

end VasiuICM
#print axioms VasiuICM.originalArithmeticCoefficientSpec_smooth
#print axioms VasiuICM.awayCompactOpenOriginalQuotientStructureMorphism_smooth
#print axioms VasiuICM.awayCompactOpenOriginalLimitQuotientMap_structureMorphism
