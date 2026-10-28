import RequestProject.Vasiu.VanishingIdealSubschemeReduced
import RequestProject.Vasiu.SchemeIdempotentEffectivityClosedThickening
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Actual reduction of the original scheme and its literal pullback along
an arbitrary base-change projection. This reduces idempotent effectivity to
the reduced proper case; it does not prove that remaining case. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM

def actualReductionIdeal (X : Scheme.{u}) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⊤

def actualReduction (X : Scheme.{u}) : Scheme.{u} := (actualReductionIdeal X).subscheme

def actualReductionι (X : Scheme.{u}) : actualReduction X ⟶ X :=
  (actualReductionIdeal X).subschemeι

instance actualReduction_isReduced (X : Scheme.{u}) : IsReduced (actualReduction X) :=
  vanishingIdeal_subscheme_isReduced X ⊤

instance actualReductionι_isClosedImmersion (X : Scheme.{u}) :
    IsClosedImmersion (actualReductionι X) := by
  dsimp only [actualReductionι]
  infer_instance

instance actualReductionι_surjective (X : Scheme.{u}) : Surjective (actualReductionι X) := by
  constructor
  intro x
  have hx : x ∈ ((actualReductionIdeal X).support : Set X) := by
    simp [actualReductionIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rwa [← (actualReductionIdeal X).range_subschemeι] at hx

/-- Properness is retained by the produced reduction over the SAME base. -/
instance actualReduction_proper {X S : Scheme.{u}} (p : X ⟶ S) [IsProper p] :
    IsProper (actualReductionι X ≫ p) := by infer_instance

/-- Literal reduction square for any original restriction morphism. -/
theorem actualReduction_idempotent_effectivity {X X₀ : Scheme.{u}} (j : X₀ ⟶ X)
    (hred : Function.Surjective
      (schemeGlobalIdempotentPullback (pullback.fst (actualReductionι X) j))) :
    Function.Surjective (schemeGlobalIdempotentPullback j) := by
  exact scheme_idempotent_restriction_surjective_of_closed_thickening
    j (pullback.fst (actualReductionι X) j) (actualReductionι X)
    (pullback.snd (actualReductionι X) j) pullback.condition.symm hred

/-- In particular, the restriction is the actual base-change projection of
an original family. Taking g to be the residue-field map gives its closed
fibre; no replacement family or unidentified fibre is inserted. -/
theorem actualReduction_baseChange_idempotent_effectivity
    {X S T : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (hred : Function.Surjective (schemeGlobalIdempotentPullback
      (pullback.fst (actualReductionι X) (pullback.fst p g)))) :
    Function.Surjective (schemeGlobalIdempotentPullback (pullback.fst p g)) :=
  actualReduction_idempotent_effectivity (pullback.fst p g) hred

end VasiuICM
#print axioms VasiuICM.actualReduction_isReduced
#print axioms VasiuICM.actualReductionι_surjective
#print axioms VasiuICM.actualReduction_baseChange_idempotent_effectivity
