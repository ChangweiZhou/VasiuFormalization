import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Rebuilt intermediate adapter. Produces actual stalk maps from properness
and actual valuation-ring stalk instances. Does NOT prove those instances from
smooth relative dimension one. The original generic morphism is never replaced. -/
universe u
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension
variable {X Y S : Scheme.{u}} [IsIntegral X]

theorem exists_stalk_lift_of_proper_of_valuation
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (η : Spec X.functionField ⟶ Y)
    (hη : η ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    ∃ φ : Spec (X.presheaf.stalk x) ⟶ Y,
      φ ≫ sY = X.fromSpecStalk x ≫ sX ∧
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ φ = η := by
  have hv : ValuativeCriterion.Existence sY := by
    have h : UniversallyClosed sY := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  have w : η ≫ sY =
      Spec.map (CommRingCat.ofHom
        (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
          (X.fromSpecStalk x ≫ sX) := by
    change η ≫ sY =
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
        (X.fromSpecStalk x ≫ sX)
    rw [← Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact hη
  let sq : ValuativeCommSq sY :=
    { R := X.presheaf.stalk x
      K := X.functionField
      i₁ := η
      i₂ := X.fromSpecStalk x ≫ sX
      commSq := ⟨w⟩ }
  obtain ⟨φ, hleft, hright⟩ := (hv sq).exists_lift
  refine ⟨φ, hright, ?_⟩
  exact hleft

/-- The nongeneric DVR hypotheses remain explicit genuine obligations. -/
theorem exists_all_stalk_lifts_of_proper_of_nongeneric_dvr
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (η : Spec X.functionField ⟶ Y)
    (hη : η ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (hDVR : ∀ x : X, x ≠ genericPoint X →
      IsDiscreteValuationRing (X.presheaf.stalk x)) :
    ∀ x : X, ∃ φ : Spec (X.presheaf.stalk x) ⟶ Y,
      φ ≫ sY = X.fromSpecStalk x ≫ sX ∧
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ φ = η := by
  intro x
  by_cases hx : x = genericPoint X
  · subst x
    letI : Field (X.presheaf.stalk (genericPoint X)) :=
      inferInstanceAs (Field X.functionField)
    exact exists_stalk_lift_of_proper_of_valuation sX sY η hη _
  · letI := hDVR x hx
    exact exists_stalk_lift_of_proper_of_valuation sX sY η hη x
end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.exists_stalk_lift_of_proper_of_valuation
#print axioms VasiuICM.RationalExtension.exists_all_stalk_lifts_of_proper_of_nongeneric_dvr
