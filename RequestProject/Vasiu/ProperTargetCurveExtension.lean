import RequestProject.Vasiu.GenericRestrictionExt
import RequestProject.Vasiu.SmoothCurveStalkValuation
import RequestProject.Vasiu.AllStalkLiftsToGlobal
import RequestProject.Vasiu.ProperStalkLifts

/-! Rebuilt composition of actual curve-stalk producer and proper extension.
Preserves SAME generic morphism; concrete P1 coordinate and finiteness not claimed. -/
namespace VasiuICM.RationalExtension
universe u
open CategoryTheory AlgebraicGeometry

theorem exists_global_of_smoothCurve_to_proper
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (sY : Y ⟶ Spec (.of K)) [IsProper sY]
    (η : Spec X.functionField ⟶ Y)
    (hη : η ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃ g : X ⟶ Y, X.fromSpecStalk (genericPoint X) ≫ g = η := by
  letI : Y.IsSeparated := by
    constructor
    have h : IsSeparated (sY ≫ Limits.terminal.from (Spec (.of K))) := inferInstance
    simpa only [Limits.terminal.comp_from] using! h
  apply exists_global_of_all_stalk_lifts sX sY η hη
  intro x
  letI : ValuationRing (X.presheaf.stalk x) := valuationRing_stalk_of_smoothCurve K sX x
  exact exists_stalk_lift_of_proper_of_valuation sX sY η hη x


/-- The produced global extension is over the SAME field base and has the SAME
supplied generic morphism. Every original stalk lift is derived, not assumed. -/
theorem exists_global_over_base_of_smoothCurve_to_proper
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (sY : Y ⟶ Spec (.of K)) [IsProper sY]
    (η : Spec X.functionField ⟶ Y)
    (hη : η ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃ g : X ⟶ Y, g ≫ sY = sX ∧
      X.fromSpecStalk (genericPoint X) ≫ g = η := by
  obtain ⟨g, hg⟩ := exists_global_of_smoothCurve_to_proper K sX sY η hη
  exact ⟨g, over_base_of_generic_restriction_eq sX sY η hη g hg, hg⟩

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.exists_global_of_smoothCurve_to_proper

#print axioms VasiuICM.RationalExtension.exists_global_over_base_of_smoothCurve_to_proper
