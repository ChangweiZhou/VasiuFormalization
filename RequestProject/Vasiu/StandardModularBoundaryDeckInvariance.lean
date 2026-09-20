import RequestProject.Vasiu.StandardModularBoundaryDeckQuotient

/-!
# The boundary's toric-target-to-adjoint functoriality coequalizes the deck action

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2)–(3): the adjoint replacement and the
  toric-part replacement; their composite is the degree-two quotient of the fine
  level-three cover by the deck involution, so the deck involution is
  *coequalized* by the comparison morphism.
* `De2, Cor. 5.4` and `Va3_src/Va3_2003.tex`, §2.4: Deligne functoriality of
  generic Shimura varieties along a finite map of quadruples, as carried by
  `ModelGeometryBoundary.finiteMapFunctoriality`.

## What is proved here

`StandardModularBoundaryDeckQuotient.isQuotientBy_finiteMapFunctoriality_hom`
records the *universal property* of the boundary's toric-target-to-adjoint
comparison as a quotient by the order-two deck action.  The predicate
`QuotientComparison.IsQuotientBy` is the universal property only; the companion
*invariance* equation `τ ≫ q = q` is proved here, along exactly the same three
bookkeeping transports:

* `invariant_transportBaseChangeMap`, `invariant_morphismBaseChangeMap`,
  `invariant_familyBaseChangeMap` — the transports;
* `deckTargetAction_comp_targetToAdjoint` — the concrete statement at the actual
  modular package, from `coverToAdjointHom_deck_invariant`;
* `deckTargetAction_comp_finiteMapFunctoriality_hom` — the boundary statement:
  the deck automorphism of the toric-target generic Shimura scheme is
  coequalized by the functoriality morphism to the adjoint datum.

This is the equation that makes [Va3, §2.4] equivariance of the generic Shimura
morphism a *theorem* at the corrected compact open subgroup, rather than a
caller input.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularBoundaryDeckInvariance

open AlgebraicGeometry CategoryTheory Limits
open QuotientComparison
open ModularCurveLiteralSemantics
open StandardModularExactGenericPackage StandardModularActualGenericBoundary
open StandardModularFixedModelBoundary
open StandardModularDeckTargetAction StandardModularDeckGenericQuotient
open StandardModularVa3FullHecke
open StandardModularVa3ComponentAction
open StandardModularCoverNormalizationTrivial

/-! ## 1. The three bookkeeping transports, for the invariance equation -/

/-- Transport of the invariance equation along an equality of reflex-prime base
maps. -/
theorem invariant_transportBaseChangeMap {E F : ReflexNumberField}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (F' : GenericShimuraBaseChangeMap X Y b)
    {tau : Y.carrier ⟶ Y.carrier} (h : tau ≫ F'.hom = F'.hom) :
    tau ≫ (transportBaseChangeMap hb F').hom = (transportBaseChangeMap hb F').hom := by
  subst hb
  exact h

/-- Deligne functoriality built from an actual morphism over one base only
postcomposes that morphism with an isomorphism, so it inherits the invariance
equation. -/
theorem invariant_morphismBaseChangeMap {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (phi : B.carrier ⟶ A.carrier)
    (hphi : phi ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom phi)
    {tau : B.carrier ⟶ B.carrier} (h : tau ≫ phi = phi) :
    tau ≫ (morphismBaseChangeMap A B phi hphi hint).hom =
      (morphismBaseChangeMap A B phi hphi hint).hom := by
  haveI : IsIso (pullback.fst A.structureMorphism
      (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
  rw [morphismBaseChangeMap_hom_eq A B phi hphi hint, ← Category.assoc, h]

/-- The family-level functoriality morphism inherits the invariance equation of
the family's own comparison morphism. -/
theorem invariant_familyBaseChangeMap {E : ReflexNumberField}
    (P : (u : ReflexPrimeDatum E) → GSVMapFamily E u) (X Y : boundary.Datum)
    (hallow : DatumMapAllowed Y X)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w)
    {tau : ((P w).obj Y).carrier ⟶ ((P w).obj Y).carrier}
    (hq : tau ≫ (P w).map Y X hallow = (P w).map Y X hallow) :
    tau ≫ (familyBaseChangeMap P X Y hallow h hlo).hom =
      (familyBaseChangeMap P X Y hallow h hlo).hom := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  rw [familyBaseChangeMap]
  exact invariant_transportBaseChangeMap _ _
    (invariant_morphismBaseChangeMap ((P v).obj X) ((P v).obj Y) ((P v).map Y X hallow)
      ((P v).map_over Y X hallow) ((P v).map_integral Y X hallow) hq)

/-! ## 2. The concrete statement at the actual modular package -/

variable {p : ℕ} {hp : p.Prime}

/-- **The toric-target-to-adjoint morphism of the actual modular package
coequalizes the transported deck involution** ([Va3, §3.2.7(2)]).

The concrete input is `coverToAdjointHom_deck_invariant`: the cover-to-adjoint
morphism is `Spec` of the inclusion of the `σ`-fixed subring, which `σ` fixes. -/
theorem deckTargetAction_comp_targetToAdjoint (hp5 : 5 ≤ p) :
    (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2))).toHom ≫
        (exactModularGenericPackage p hp hp5).targetToAdjoint =
      (exactModularGenericPackage p hp hp5).targetToAdjoint := by
  have htau : (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2))).toHom =
      (coverToTargetIso p hp hp5).symm.hom ≫ StandardModularAdjointGenericObject.deckSchemeAut ≫
        (coverToTargetIso p hp hp5).symm.inv := by
    rw [deckTargetAction, Va3GenericComponentComparison.transportAction_toHom,
      deckCoverAction_generator, deckCoverAut_toHom]
    rfl
  have hmap : (coverToTargetIso p hp hp5).symm.hom ≫
      StandardModularAdjointGenericObject.coverToAdjointHom =
      (exactModularGenericPackage p hp hp5).targetToAdjoint := rfl
  rw [htau, ← hmap, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    StandardModularAdjointGenericObject.coverToAdjointHom_deck_invariant]

/-! ## 3. The boundary statement -/

/-- **The boundary's toric-target-to-adjoint functoriality morphism coequalizes
the order-two deck action.**

This is the invariance half of
`StandardModularBoundaryDeckQuotient.isQuotientBy_finiteMapFunctoriality_hom`,
proved along the same chain of bookkeeping transports. -/
theorem deckTargetAction_comp_finiteMapFunctoriality_hom (hp5 : 5 ≤ p)
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.target) (.adjoint) H₁ H₂
      (basePrime p hp) v₂) :
    ((gsvAutCongr (actualModularBoundary_target (exactModularGenericPackage p hp hp5)
          G₁ H₁)).symm
        (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)))).toHom ≫
        ((actualModularBoundary (exactModularGenericPackage p hp hp5)).finiteMapFunctoriality
          f).hom =
      ((actualModularBoundary (exactModularGenericPackage p hp hp5)).finiteMapFunctoriality
        f).hom := by
  refine invariant_familyBaseChangeMap (fun u => familyAt (exactModularGenericPackage p hp hp5)
    _ u) (.adjoint) (.target) _ _ _ ?_
  have key : ∀ (Fam : GSVMapFamily (boundary.reflexField (.adjoint)) (basePrime p hp)),
      Fam = packageFamily (exactModularGenericPackage p hp hp5) →
      ∀ (hT : Fam.obj (.target) =
          (exactModularGenericPackage p hp hp5).targetObject)
        (hallow : DatumMapAllowed (.target) (.adjoint)),
        ((gsvAutCongr hT).symm
            (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)))).toHom ≫
            Fam.map (.target) (.adjoint) hallow =
          Fam.map (.target) (.adjoint) hallow := by
    rintro Fam rfl hT hallow
    have hTrfl : hT = rfl := Subsingleton.elim _ _
    subst hTrfl
    exact deckTargetAction_comp_targetToAdjoint hp5
  exact key _ (familyAt_base (exactModularGenericPackage p hp hp5)) _ _

end StandardModularBoundaryDeckInvariance
end VasiuICM
