import RequestProject.Reuse.AnthropicBoundedModelFamily
import RequestProject.Vasiu.StandardModularUniversalDrinfeldGenericAbelian

/-! # Actual finite flat models for the original generic elliptic curve

The properness of the original generic group constructs a finite family of
affine integral models catching all index-one valuation points. These are the
actual first models used by Néron smoothening, not an assumed Néron model.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [Algebra (CoordinateRing R) K]

instance universalDrinfeldGenericGroup_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (universalDrinfeldGenericGroup R K).hom := by
  haveI : SmoothOfRelativeDimension 1 (universalAbelianScheme R).toCommGroupSchemeOver.hom :=
    projectiveCurveToBase_smoothOfRelativeDimension R
  change SmoothOfRelativeDimension 1 (pullback.snd
    (universalAbelianScheme R).toCommGroupSchemeOver.hom
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))))
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  exact MorphismProperty.pullback_snd _ _ inferInstance

/-- The original generic elliptic group has a finite family of flat affine
models catching every index-one valuation point over the DVR. -/
theorem exists_universalDrinfeldGenericModelFamily
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra O K] [IsFractionRing O K] :
    ∃ M : ModelFamily O K (universalDrinfeldGenericGroup R K).hom,
      Finite M.ι ∧
      (∀ i, IsAffine (M.X i) ∧ IsSeparated (M.str i) ∧ Flat (M.str i) ∧
        LocallyOfFiniteType (M.str i) ∧ QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints :=
  NeronModelInfra.exists_modelFamily_finite_catchesIndexOnePoints_of_isProper
    K (universalDrinfeldGenericGroup R K).hom

end VasiuICM.StandardModularUniversalProjectiveCurve
