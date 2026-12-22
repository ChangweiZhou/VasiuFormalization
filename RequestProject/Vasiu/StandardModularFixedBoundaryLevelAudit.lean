import RequestProject.Vasiu.StandardModularFixedModelBoundary
import RequestProject.Vasiu.StandardModularLevelThreeGenericScheme
import RequestProject.Vasiu.M1Production

/-!
# Audit of the fixed modular model-geometry boundary at the exact M1 indices

This module answers, inside Lean, the question

> at every generic Shimura index actually consumed by modular `M1`, is the
> scheme carried by `StandardModularFixedModelBoundary.modularModelGeometryBoundary`
> the mathematically correct generic Shimura variety for that datum and level?

## Step A — the exact production indices

`ModularCurveLiteralSemantics.correctedPreabelianTransferData` fixes the
following four generic Shimura objects, and they are the only ones the modular
production consumes (see `CorrectedPreabelianTransferData.coverGenericShimuraVariety`,
`coverGenericShimuraVarietyAtCoverPrime`, `baseGenericShimuraVariety` and
`targetGenericShimuraVariety`):

| role | group | finite adelic level | datum | reflex field | prime |
|---|---|---|---|---|---|
| Hodge cover (source) | `ModularCurveShimura.rationalGroup` = `GL₂` | `standardModularCoverPrimeToPFiniteAdelicLevel … (three)` = `H_p K^p(3)` | `.cover` | `E(G^ad,X^ad) = ℚ` | `basePrime p hp` |
| Hodge cover at its own prime | `GL₂` | the same | `.cover` | `E(G₁,X₁) = ℚ` | `coverPrime = basePrime` |
| adjoint / base | `ModularCurveShimura.adjointGroup` = `PGL₂` | `standardModularAdjointPrimeToPFiniteAdelicLevel … (three)` | `.adjoint` | `ℚ` | `basePrime p hp` |
| toric target | `ModularCurveToricTarget.group` = `GL₂ × Gₘ` | `toricTargetPrimeToPFiniteAdelicLevel … (three)` | `.target` | `ℚ` | `targetPrime = basePrime` |

`genericShimuraVariety_index_blind` proves that the fixed boundary's
interpretation does not look at the group, the level or the datum at all: it is
a function of the reflex prime alone.  Consequently all four objects above are
*literally the same* object, the fixed rational fine level-three modular scheme
(`coverObject_eq_levelThree`, `adjointObject_eq_levelThree`,
`targetObject_eq_levelThree` and the derived equalities).

## Step B — what the identifications mean, and the regression

The four indices split into two genuinely different situations.

*Legitimate.*  The Hodge cover appears twice, at `basePrime` and at
`coverPrime`; those two records are the same prime of the same field
(`ModularCurveLiteralSemantics`-level `coverPrime_eq`), so identifying the two
objects is an equality of reflex primes, not a claim about Shimura varieties.

*Not legitimate.*  The adjoint object and the toric-target object are the
generic Shimura varieties of *different* Shimura data, related to the Hodge
cover by the represented group morphisms

* `GL2Adjoint.adjointQuotient : GL₂ ⟶ PGL₂` (central quotient), and
* `ModularCurveToricTarget.toCover : GL₂ × Gₘ ⟶ GL₂` (first projection),
* `ModularCurveToricTarget.toAdjoint : GL₂ × Gₘ ⟶ PGL₂` (their composite),

and *none of these is an isomorphism*: `toCover_not_injective_on_rationalPoints`
and `toAdjoint_not_injective_on_rationalPoints` exhibit two distinct rational
points with the same image, and `adjointQuotient` has the represented central
kernel `GL2Adjoint.centre`.  A quotient map between two distinct Shimura
varieties is not an isomorphism between them, and equality of reflex fields
(all three are `ℚ`, `ModularCurveLiteralSemantics.reflexField_eq_rat`) does not
produce one.

Nevertheless the fixed boundary asserts, for *every* such pair,

* equality of the two generic Shimura varieties
  (`targetObject_eq_coverObject`, `adjointObject_eq_coverObject`), and
* that Deligne functoriality between them is an isomorphism
  (`StandardModularFixedModelBoundary.modularModelGeometryBoundary_functoriality_hom_isIso`,
  restated here as `functoriality_isIso_at_noninjective_group_morphism`).

Since the interpretation never inspects the group, the level or the datum,
these assertions are not consequences of any modular-curve theorem in this
repository: they are built into the interpretation.  This is recorded as a
specification defect of the fixed boundary; the identifications it makes are
*stipulated*, and at the adjoint index the stipulation identifies a Shimura
variety with a nontrivial finite quotient of itself.

Nothing in this module weakens the production, and nothing here asserts the
negation of the stipulated identifications: it delimits precisely what the
fixed boundary proves (nothing about levels or groups) and what it merely
assumes.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularFixedBoundaryLevelAudit

open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularLevelThreeGenericScheme

variable (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p)

/-! ## Step A.  The exact production levels -/

/-- The exact finite adelic level of the Hodge-cover index consumed by modular
`M1`: `H_p K^p(3)` on `GL₂`. -/
abbrev coverProductionLevel : FiniteAdelicLevel ModularCurveShimura.rationalGroup :=
  standardModularCoverPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The exact finite adelic level of the adjoint/base index consumed by modular
`M1`, on `PGL₂`. -/
abbrev adjointProductionLevel : FiniteAdelicLevel ModularCurveShimura.adjointGroup :=
  standardModularAdjointPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The exact finite adelic level of the toric-target index consumed by modular
`M1`, on `GL₂ × Gₘ`. -/
abbrev targetProductionLevel : FiniteAdelicLevel ModularCurveToricTarget.group :=
  toricTargetPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-! ## Step A.  The fixed interpretation is blind to group, level and datum -/

/-- **The fixed modular interpretation is a function of the reflex prime
alone.**  It does not inspect the represented group, the finite adelic level or
the Shimura datum. -/
theorem genericShimuraVariety_index_blind
    (G G' : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G)
    (H' : FiniteAdelicLevel G') (X X' : boundary.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    (modularModelGeometryBoundary p hp).genericShimuraVariety G H X E w =
      (modularModelGeometryBoundary p hp).genericShimuraVariety G' H' X' E w :=
  rfl

/-! ## Step A.  The three production objects are the one fixed scheme -/

/-- The Hodge-cover generic object at the production index is the fixed
rational fine level-three modular scheme. -/
theorem coverObject_eq_levelThree :
    (modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveShimura.rationalGroup (coverProductionLevel p hp five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      fixedGenericShimuraVariety p hp
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _) :=
  modularGenericShimuraVariety_base p hp

/-- The adjoint/base generic object at the production index is the *same*
fixed rational fine level-three modular scheme. -/
theorem adjointObject_eq_levelThree :
    (modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveShimura.adjointGroup (adjointProductionLevel p hp five_le_p)
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      fixedGenericShimuraVariety p hp
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _) :=
  modularGenericShimuraVariety_base p hp

/-- The toric-target generic object at the production index is again the same
fixed rational fine level-three modular scheme. -/
theorem targetObject_eq_levelThree :
    (modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveToricTarget.group (targetProductionLevel p hp five_le_p)
        (.target) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      fixedGenericShimuraVariety p hp
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _) :=
  modularGenericShimuraVariety_base p hp

/-- **The adjoint index and the Hodge-cover index carry the same object.** -/
theorem adjointObject_eq_coverObject :
    (modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveShimura.adjointGroup (adjointProductionLevel p hp five_le_p)
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      (modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveShimura.rationalGroup (coverProductionLevel p hp five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) :=
  rfl

/-- **The toric-target index and the Hodge-cover index carry the same
object.** -/
theorem targetObject_eq_coverObject :
    (modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveToricTarget.group (targetProductionLevel p hp five_le_p)
        (.target) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      (modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveShimura.rationalGroup (coverProductionLevel p hp five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) :=
  rfl

/-! ## Step B.  The identified Shimura data are genuinely different -/

/-- **The toric target is not the Hodge cover.**  The represented morphism
`GL₂ × Gₘ ⟶ GL₂` used by the production is the first projection, and it is not
injective on rational points: the extra `Gₘ` supplies a nontrivial fibre.  This
is `ModularCurveToricTarget.exists_distinct_points_same_cover_image`, recorded
here as a step of the audit. -/
theorem toCover_not_injective_on_rationalPoints :
    ¬ Function.Injective
      (AffineGroupHopf.Hom.pointsMap (A := ℚ) ModularCurveToricTarget.toCover) := by
  obtain ⟨x, y, hxy, h⟩ :=
    ModularCurveToricTarget.exists_distinct_points_same_cover_image
  exact fun hinj => hxy (hinj h)

/-- **The toric target is not the adjoint object either.**  The represented
morphism `GL₂ × Gₘ ⟶ PGL₂` used by the production factors through the same
projection, hence is not injective on rational points. -/
theorem toAdjoint_not_injective_on_rationalPoints :
    ¬ Function.Injective
      (AffineGroupHopf.Hom.pointsMap (A := ℚ) ModularCurveToricTarget.toAdjoint) := by
  obtain ⟨x, y, hxy, h⟩ :=
    ModularCurveToricTarget.exists_distinct_points_same_cover_image
  have key : ∀ z : ModularCurveToricTarget.group.Points ℚ,
      AffineGroupHopf.Hom.pointsMap (A := ℚ) ModularCurveToricTarget.toAdjoint z =
        AffineGroupHopf.Hom.pointsMap (A := ℚ) GL2Adjoint.adjointQuotient
          (AffineGroupHopf.Hom.pointsMap (A := ℚ) ModularCurveToricTarget.toCover z) := by
    intro z
    show AffineGroupHopf.Hom.pointsMap (A := ℚ)
        (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
          ModularCurveToricTarget.toCover) z = _
    rw [AffineGroupHopf.Hom.pointsMap_comp]
  intro hinj
  exact hxy (hinj (by rw [key x, key y, h]))

/-- **The regression.**

At the production indices the fixed boundary identifies two generic Shimura
varieties whose Shimura data are connected by a represented group morphism that
is *not* injective on rational points, and it simultaneously makes Deligne
functoriality between them an isomorphism.  Both statements are consequences of
the interpretation being blind to the group, the level and the datum; neither
is a consequence of a modular-curve theorem. -/
theorem fixedBoundary_identifies_distinct_shimura_data :
    ((modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveToricTarget.group (targetProductionLevel p hp five_le_p)
        (.target) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      (modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveShimura.rationalGroup (coverProductionLevel p hp five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)) ∧
      ¬ Function.Injective
        (AffineGroupHopf.Hom.pointsMap (A := ℚ) ModularCurveToricTarget.toCover) ∧
      ¬ Function.Injective
        (AffineGroupHopf.Hom.pointsMap (A := ℚ) ModularCurveToricTarget.toAdjoint) :=
  ⟨rfl, toCover_not_injective_on_rationalPoints,
    toAdjoint_not_injective_on_rationalPoints⟩

/-- **Deligne functoriality is made an isomorphism at every index pair.**

For every finite map of modular Shimura quadruples — in particular for the
toric-target-to-Hodge-cover map and for the toric-target-to-adjoint map, whose
group morphisms are not injective — the comparison morphism supplied by the
fixed boundary is an isomorphism.  This is exactly the assertion that must be
audited, restated at the boundary. -/
theorem functoriality_isIso_at_noninjective_group_morphism
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : boundary.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (boundary.reflexField X₁)}
    {v₂ : ReflexPrimeDatum (boundary.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) :
    IsIso ((modularModelGeometryBoundary p hp).finiteMapFunctoriality f).hom :=
  modularModelGeometryBoundary_functoriality_hom_isIso p hp f

end StandardModularFixedBoundaryLevelAudit
end VasiuICM
