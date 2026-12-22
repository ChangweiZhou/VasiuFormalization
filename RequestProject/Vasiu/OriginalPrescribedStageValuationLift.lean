import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit
import RequestProject.Vasiu.ProperGenericSectionValuationExtension

/-! Properness of each ACTUAL finite stage extends a compatible generic point
uniquely over a valuation ring, relative to an already constructed base map.
This is the native valuative square itself; no stage lifting premise is used. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R0 R K : Type) [CommRing R0] [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem originalPrescribedStage_existsUnique_valuationLift (i : ThreeDivisibleUnitDrinfeldLevel R0)
    (b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (CoordinateRing R0)))
    (h : Spec (CommRingCat.of K) ⟶
      Spec (CommRingCat.of (originalPrescribedDrinfeldAlgebra R0 i.val i.property).carrier))
    (hbase : h ≫ (originalPrescribedDrinfeldAlgebra R0 i.val i.property).baseMap =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ b) :
    ∃! s : Spec (CommRingCat.of R) ⟶
        Spec (CommRingCat.of (originalPrescribedDrinfeldAlgebra R0 i.val i.property).carrier),
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = h ∧
      s ≫ (originalPrescribedDrinfeldAlgebra R0 i.val i.property).baseMap = b := by
  let p := (originalPrescribedDrinfeldAlgebra R0 i.val i.property).baseMap
  letI : IsFinite p := by
    dsimp only [p]
    rw [(originalPrescribedDrinfeldAlgebra R0 i.val i.property).baseMap_eq_spec]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let V : ValuativeCommSq p := {
    R := R
    K := K
    i₁ := h
    i₂ := b
    commSq := ⟨hbase⟩ }
  have hv : ValuativeCriterion p := by
    have hp : IsProper p := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    change ((ValuativeCriterion p ∧ QuasiCompact p) ∧ QuasiSeparated p) ∧
      LocallyOfFiniteType p at hp
    exact hp.1.1.1
  obtain ⟨hu⟩ := hv V
  letI : Unique V.commSq.LiftStruct := hu
  refine ⟨(default : V.commSq.LiftStruct).l,
    ⟨(default : V.commSq.LiftStruct).fac_left,
      (default : V.commSq.LiftStruct).fac_right⟩,?_⟩
  intro s hs
  let L : V.commSq.LiftStruct := { l := s, fac_left := hs.1, fac_right := hs.2 }
  exact congrArg (fun z : V.commSq.LiftStruct => z.l) (Subsingleton.elim L default)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedStage_existsUnique_valuationLift
