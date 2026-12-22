import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import RequestProject.Open.FlatSchematicClosureTarget

/-!
# Integral-domain fraction-field closure (Vasiu §4.3.7(3))

This is the standalone source-facing façade for the project's genuine
fraction-field contraction mathematics.  Its input is an integral noetherian
base `A`, a fraction field `𝒦 = Frac(A)`, an affine group over `A`, and a Hopf
ideal cutting out a subgroup of its constructed generic fibre.

The layer models Vasiu §4.3.7(3): contraction constructs the schematic closure,
flatness makes it a group subscheme, and extension–contraction recovers its
generic fibre.  It is deliberately separate from corrected AE.3 §4.3.6(3),
whose descent base `R` is only reduced and whose generic objects are
π-localizations rather than fraction fields.

The implementation theorems remain in `GenericFibreLocalization` and
`GenericFibreSubgroupData`; this namespace gives them scope-accurate public
names without duplicating their mathematics.
-/

namespace VasiuICM.IntegralFractionFieldClosure

universe u v

/-- The complete input of the integral-domain fraction-field closure library. -/
abbrev Input := GenericFibreSubgroupData.{u, v}

/-- The schematic-closure ideal `O(G_A) ∩ J`. -/
noncomputable abbrev schematicClosureIdeal (D : Input) : Ideal D.ambient.Coord :=
  D.contractedIdeal

/-- Extension of the schematic-closure ideal recovers the prescribed
fraction-field Hopf ideal. -/
theorem map_schematicClosureIdeal (D : Input) :
    Ideal.map D.toGeneric (schematicClosureIdeal D) = D.genericIdeal.toIdeal :=
  D.map_contractedIdeal_eq

/-- The counit vanishes on the contracted closure ideal. -/
theorem counit_eq_zero_of_mem_schematicClosureIdeal (D : Input)
    (a : D.ambient.Coord) (ha : a ∈ schematicClosureIdeal D) :
    Coalgebra.counit (R := D.R) a = 0 :=
  D.counit_eq_zero_of_mem_contractedIdeal a ha

/-- The contracted closure ideal is stable under the antipode. -/
theorem antipode_mem_schematicClosureIdeal (D : Input)
    (a : D.ambient.Coord) (ha : a ∈ schematicClosureIdeal D) :
    HopfAlgebra.antipode D.R a ∈ schematicClosureIdeal D :=
  D.antipode_mem_contractedIdeal a ha

/-- **Named external hypothesis: radicality of the fraction-field subgroup's
Hopf ideal.**  This is only the final consequence
`reductive ⇒ smooth ⇒ reduced ⇒ radical`; it is not a formalization of
reductivity.  Its placement here prevents a field-level hypothesis from being
mistaken for data of the π-localized corrected-AE.3 package. -/
structure GenericIdealRadicalityHypothesis (D : Input) where
  hypothesisName : String :=
    "Vasiu §4.3.7(3) fraction-field layer: the prescribed generic-fibre Hopf ideal is radical; this is not a formalization of reductivity"
  genericIdeal_isRadical : D.genericIdeal.toIdeal.IsRadical

set_option synthInstance.maxHeartbeats 100000 in
/-- The sole formal consequence consumed from
`GenericIdealRadicalityHypothesis`: the fraction-field subgroup has reduced
coordinate algebra. -/
theorem genericFibreSubgroup_isReduced (D : Input)
    (H : GenericIdealRadicalityHypothesis D) :
    IsReduced ((D.ambient.genericFibre D.K).Coord ⧸ D.genericIdeal.toIdeal) :=
  Ideal.isRadical_iff_quotient_reduced _ |>.mp H.genericIdeal_isRadical

end VasiuICM.IntegralFractionFieldClosure
