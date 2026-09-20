import RequestProject.Vasiu.StandardModularDeckGenericQuotient
import RequestProject.Vasiu.StandardModularVa3FullHeckeStabilizer

/-!
# The boundary's toric-target-to-adjoint functoriality is the deck quotient

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2)–(3): the adjoint replacement and the
  toric-part replacement; the composite of the two is the degree-two quotient
  of the fine level-three cover by the deck involution.
* `De2, Cor. 5.4` and `Va3_src/Va3_2003.tex`, §2.4: Deligne functoriality of
  generic Shimura varieties along a finite map of quadruples, as carried by
  `ModelGeometryBoundary.finiteMapFunctoriality`.

## What is proved here

The quotient universal property of the *boundary's* toric-target-to-adjoint
comparison morphism at the actual modular production index.  The concrete
statement (`StandardModularDeckGenericQuotient`) is transported through the
three bookkeeping layers of the boundary:

* `isQuotientBy_transportBaseChangeMap` — transport along an equality of
  reflex-prime base maps;
* `isQuotientBy_morphismBaseChangeMap` — the passage from an actual morphism to
  Deligne functoriality into the pullback, which only postcomposes with an
  isomorphism;
* `isQuotientBy_familyBaseChangeMap` — the family-level statement;
* `isQuotientBy_finiteMapFunctoriality_hom` — the boundary statement at the
  actual modular package: the functoriality morphism of a finite map of
  quadruples from the toric-target datum to the adjoint datum is the quotient
  of the toric-target generic Shimura scheme by the order-two deck action
  transported by `deckAmbientActionAt`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularBoundaryDeckQuotient

open AlgebraicGeometry CategoryTheory Limits
open QuotientComparison
open ModularCurveLiteralSemantics
open StandardModularExactGenericPackage StandardModularActualGenericBoundary
open StandardModularFixedModelBoundary
open StandardModularDeckTargetAction StandardModularDeckGenericQuotient
open StandardModularVa3FullHecke
open StandardModularVa3ComponentAction
open StandardModularCoverNormalizationTrivial

/-! ## 1. The three bookkeeping transports -/

/-- Transport of the quotient property along an equality of reflex-prime base
maps. -/
theorem isQuotientBy_transportBaseChangeMap {E F : ReflexNumberField}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (F' : GenericShimuraBaseChangeMap X Y b)
    {tau : Y.carrier ⟶ Y.carrier} (h : IsQuotientBy tau F'.hom) :
    IsQuotientBy tau (transportBaseChangeMap hb F').hom := by
  subst hb
  exact h

/-- Deligne functoriality built from an actual morphism over one base only
postcomposes that morphism with an isomorphism, so it inherits the quotient
property. -/
theorem isQuotientBy_morphismBaseChangeMap {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (phi : B.carrier ⟶ A.carrier)
    (hphi : phi ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom phi)
    {tau : B.carrier ⟶ B.carrier} (h : IsQuotientBy tau phi) :
    IsQuotientBy tau (morphismBaseChangeMap A B phi hphi hint).hom := by
  haveI : IsIso (pullback.fst A.structureMorphism
      (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
  rw [morphismBaseChangeMap_hom_eq A B phi hphi hint]
  exact h.comp_iso (asIso (pullback.fst A.structureMorphism
    (𝟙 (ICMGeometry.genericBase v.localRing)))).symm

/-- The family-level functoriality morphism inherits the quotient property of
the family's own comparison morphism. -/
theorem isQuotientBy_familyBaseChangeMap {E : ReflexNumberField}
    (P : (u : ReflexPrimeDatum E) → GSVMapFamily E u) (X Y : boundary.Datum)
    (hallow : DatumMapAllowed Y X)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w)
    {tau : ((P w).obj Y).carrier ⟶ ((P w).obj Y).carrier}
    (hq : IsQuotientBy tau ((P w).map Y X hallow)) :
    IsQuotientBy tau (familyBaseChangeMap P X Y hallow h hlo).hom := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  rw [familyBaseChangeMap]
  exact isQuotientBy_transportBaseChangeMap _ _
    (isQuotientBy_morphismBaseChangeMap ((P v).obj X) ((P v).obj Y)
      ((P v).map Y X hallow) ((P v).map_over Y X hallow) ((P v).map_integral Y X hallow) hq)

/-! ## 2. The boundary statement at the actual modular package -/

variable {p : ℕ} {hp : p.Prime}

/-- **The boundary's toric-target-to-adjoint comparison is the order-two deck
quotient.**

At the actual modular production index the generic Shimura morphism attached by
`actualModularBoundary` to a finite map of quadruples from the toric-target
datum to the adjoint datum is exactly the composite
`targetToCover ≫ coverToAdjoint` of the actual package, followed by
isomorphisms; by `StandardModularDeckGenericQuotient` that composite is the
quotient of the toric-target generic Shimura scheme by the deck involution
([Va3, §3.2.7(2)]). -/
theorem isQuotientBy_finiteMapFunctoriality_hom (hp5 : 5 ≤ p)
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.target) (.adjoint) H₁ H₂
      (basePrime p hp) v₂) :
    IsQuotientBy
      ((gsvAutCongr (actualModularBoundary_target (exactModularGenericPackage p hp hp5)
          G₁ H₁)).symm
        (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)))).toHom
      ((actualModularBoundary (exactModularGenericPackage p hp hp5)).finiteMapFunctoriality
        f).hom := by
  refine isQuotientBy_familyBaseChangeMap (fun u => familyAt (exactModularGenericPackage p hp hp5)
    _ u) (.adjoint) (.target) _ _ _ ?_
  -- now the statement only involves the family at the modular reflex prime
  have key : ∀ (Fam : GSVMapFamily (boundary.reflexField (.adjoint)) (basePrime p hp)),
      Fam = packageFamily (exactModularGenericPackage p hp hp5) →
      ∀ (hT : Fam.obj (.target) =
          (exactModularGenericPackage p hp hp5).targetObject)
        (hallow : DatumMapAllowed (.target) (.adjoint)),
        IsQuotientBy
          ((gsvAutCongr hT).symm
            (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)))).toHom
          (Fam.map (.target) (.adjoint) hallow) := by
    rintro Fam rfl hT hallow
    have hTrfl : hT = rfl := Subsingleton.elim _ _
    subst hTrfl
    exact isQuotientBy_deckTargetAction_targetToAdjoint p hp hp5
  exact key _ (familyAt_base (exactModularGenericPackage p hp hp5)) _ _

end StandardModularBoundaryDeckQuotient
end VasiuICM
