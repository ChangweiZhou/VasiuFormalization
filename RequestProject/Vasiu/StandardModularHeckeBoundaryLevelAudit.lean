import RequestProject.Vasiu.StandardModularHeckeProduction

/-!
# Hostile audit of the generic indices in the prime-to-p modular production

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3 distinguishes the full prime-to-`p`
  integral model from each compact-open quotient.
* `Va3_src/Va3_2003.tex`, §3.2.7(3) and Lemma 6.2.3 use finite maps between
  the generic Shimura varieties at their exact levels.
* `Vasiu_integral_models_streamlined.tex`, §8.1 uses the Hodge-cover, adjoint,
  and toric-target objects separately.

This audit records a remaining defect after the finite-level extension-property
repair.  The new production no longer uses the fine level-three scheme as the
full integral canonical model, but its `ModelGeometryBoundary` is still
level-blind: at the modular reflex prime it assigns the generic fibre of the
full prime-to-`p` model to every group/datum/finite-level index.  Consequently
its finite-map morphisms are isomorphisms by construction, rather than by the
toric class-set calculation or the central-isogeny quotient theorem required by
the source.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularHeckeBoundaryLevelAudit

open CategoryTheory
open ModularCurveLiteralSemantics
open StandardModularGenericBoundary
open StandardModularHeckePrimeToPModel

variable {p : ℕ} {hp : p.Prime}
variable (X : ModularPrimeToPICM p hp) (five_le_p : 5 ≤ p)

/-- The exact Hodge-cover finite adelic level consumed by modular M1 is the
principal level-three level on represented `GL₂`. -/
abbrev coverProductionLevel : FiniteAdelicLevel ModularCurveShimura.rationalGroup :=
  standardModularCoverPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The exact adjoint/base finite adelic level consumed by modular M1 is the
image of the principal level-three `GL₂` level in represented `PGL₂`. -/
abbrev adjointProductionLevel : FiniteAdelicLevel ModularCurveShimura.adjointGroup :=
  standardModularAdjointPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The exact toric-target finite adelic level consumed by modular M1 is the
product level on represented `GL₂ × Gₘ`, with principal level three on its
toric factor. -/
abbrev targetProductionLevel : FiniteAdelicLevel ModularCurveToricTarget.group :=
  toricTargetPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- **Residual level blindness at the Hodge-cover index.**  The generic object
stored at the exact principal-level-three cover index is the generic fibre of
the full prime-to-`p` base model.  This is an index assignment, not the marked
level-three uniformization theorem. -/
theorem coverObject_eq_fullGeneric :
    X.heckeBoundary.genericShimuraVariety
        ModularCurveShimura.rationalGroup (coverProductionLevel (p := p) (hp := hp) five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      X.genericObject :=
  boundaryOfGeneric_genericShimuraVariety_base p hp X.genericObject
    X.genericObject_testClass _ _ _

/-- **Residual level blindness at the adjoint index.**  The generic object at
the exact adjoint image level is the same full generic object.  No quotient by
the central isogeny `GL₂ → PGL₂` enters this equality. -/
theorem adjointObject_eq_fullGeneric :
    X.heckeBoundary.genericShimuraVariety
        ModularCurveShimura.adjointGroup (adjointProductionLevel (p := p) (hp := hp) five_le_p)
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      X.genericObject :=
  boundaryOfGeneric_genericShimuraVariety_base p hp X.genericObject
    X.genericObject_testClass _ _ _

/-- **Residual level blindness at the toric-target index.**  The generic object
at the exact `GL₂ × Gₘ` target level is the same full generic object.  The toric
class-set calculation does not enter this equality. -/
theorem targetObject_eq_fullGeneric :
    X.heckeBoundary.genericShimuraVariety
        ModularCurveToricTarget.group (targetProductionLevel (p := p) (hp := hp) five_le_p)
        (.target) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      X.genericObject :=
  boundaryOfGeneric_genericShimuraVariety_base p hp X.genericObject
    X.genericObject_testClass _ _ _

/-- The cover and adjoint generic objects in the current production boundary
are equal before applying the represented central quotient.  Thus this equality
cannot serve as the required quotient theorem. -/
theorem coverObject_eq_adjointObject :
    X.heckeBoundary.genericShimuraVariety
        ModularCurveShimura.rationalGroup (coverProductionLevel (p := p) (hp := hp) five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      X.heckeBoundary.genericShimuraVariety
        ModularCurveShimura.adjointGroup (adjointProductionLevel (p := p) (hp := hp) five_le_p)
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) := by
  rw [coverObject_eq_fullGeneric, adjointObject_eq_fullGeneric]

/-- The toric-target and cover generic objects in the current production
boundary are equal before applying the toric class-set calculation.  Thus this
equality cannot serve as the required arithmetic comparison. -/
theorem targetObject_eq_coverObject :
    X.heckeBoundary.genericShimuraVariety
        ModularCurveToricTarget.group (targetProductionLevel (p := p) (hp := hp) five_le_p)
        (.target) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      X.heckeBoundary.genericShimuraVariety
        ModularCurveShimura.rationalGroup (coverProductionLevel (p := p) (hp := hp) five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) := by
  rw [targetObject_eq_fullGeneric, coverObject_eq_fullGeneric]

/-- **Every finite Shimura morphism is made an isomorphism for the level-blind
reason.**  In particular this applies to both the target-to-cover and the
cover-to-adjoint production maps; therefore this theorem is not an admissible
replacement for either missing arithmetic comparison. -/
theorem functoriality_isIso_by_levelBlindBoundary
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {Y₁ Y₂ : boundary.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (boundary.reflexField Y₁)}
    {v₂ : ReflexPrimeDatum (boundary.reflexField Y₂)}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ Y₁ Y₂ H₁ H₂ v₁ v₂) :
    IsIso (X.heckeBoundary.finiteMapFunctoriality f).hom :=
  boundaryOfGeneric_functoriality_hom_isIso p hp X.genericObject
    X.genericObject_testClass f

end StandardModularHeckeBoundaryLevelAudit
end VasiuICM
