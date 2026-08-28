import RequestProject.Conditional.GoodHodgeCoverData

/-!
# Public fixed-semantic good-Hodge-cover product reduction

This module exposes Vasiu §6.5.1 only after one `HodgeCoverTheory` has fixed all
geometric meanings.  The standard quasi-product and product-preservation facts
remain explicit interfaces; the linear product is constructed in Lean.
-/

namespace VasiuICM

universe u

/-- **Public form of Vasiu's product reduction (§6.5.1).**  This is a reduction
to exact fixed-semantic quasi-product, Deligne, reflex, integral-model, and
product-preservation theorems. -/
def goodHodgeCover_simpleFactors_to_product
    (T : HodgeCoverTheory.{u})
    (A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T)
    (samePrime : A₁.p = A₂.p)
    (C₁ : GoodHodgeCoverData T A₁) (C₂ : GoodHodgeCoverData T A₂)
    (Q : HodgeQuasiProductConstruction T A₁ A₂ C₁ C₂)
    (hDatum : T.IsHodgeDatum (A₁.Group × A₂.Group) (T.DatumProduct A₁.Datum A₂.Datum))
    (sourceModel : T.IntegralModel (A₁.Group × A₂.Group) A₁.p)
    (sourceUnramified : T.IsUnramified A₁.p sourceModel)
    (sourceLevel : T.HyperspecialLevel (A₁.Group × A₂.Group) A₁.p)
    (R : ProductReflexAndIsogenyTheorem T A₁ A₂ C₁ C₂ Q
      (adjointAbelianShimuraDatumAtPrime_product T A₁ A₂ samePrime hDatum
        sourceModel sourceUnramified sourceLevel))
    (segreCompatible : SegreCompatible C₁.goodLatticeContext.embedding
      ((C₂.goodLatticeContext.castPrime (hq := A₁.p_prime) samePrime.symm).embedding)
      Q.productGroupEquiv) :
    GoodHodgeCoverData T
      (adjointAbelianShimuraDatumAtPrime_product T A₁ A₂ samePrime hDatum
        sourceModel sourceUnramified sourceLevel) :=
  goodHodgeCover_product T A₁ A₂ samePrime C₁ C₂ Q hDatum sourceModel
    sourceUnramified sourceLevel R segreCompatible

end VasiuICM

#print axioms VasiuICM.goodHodgeCover_simpleFactors_to_product
