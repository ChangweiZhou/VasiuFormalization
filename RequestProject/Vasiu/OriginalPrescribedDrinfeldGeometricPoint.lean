import RequestProject.Vasiu.OriginalPrescribedDrinfeldBasisClassifier
import RequestProject.Vasiu.UniversalGeometricPrescribedArbitraryBasis

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual geometric points of the prescribed refinement of the ORIGINAL
chosen Drinfeld package. The full basis and its prescribed lower-three
alignment are produced, not supplied. No replacement representing algebra
or geometric-point premise is introduced. -/
/- V2: mathematical body unchanged. Recheck against the repaired joint-import
dependency: the original Crystalline lowering declaration is now named
IsDrinfeldBasisOver.lower_schemeTest and its exact LevelForget caller updated.
The independent checked Vasiu lower theorem retains its existing name. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem exists_originalPrescribedDrinfeld_geometricPoint
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]
    {i : UnitDrinfeldLevel R} (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) :
    ∃ l : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of D.carrier),
      l ≫ D.baseMap = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) := by
  obtain ⟨P,Q,hb,hP,hQ⟩ := universalGeometric_exists_prescribed_arbitrary_basis
    R K i.val i.two_le hthree i.isUnit
  obtain ⟨l,hl,_,_⟩ := exists_originalPrescribedDrinfeld_point_of_basis R K D P Q hb hP hQ
  exact ⟨l,hl⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_originalPrescribedDrinfeld_geometricPoint
