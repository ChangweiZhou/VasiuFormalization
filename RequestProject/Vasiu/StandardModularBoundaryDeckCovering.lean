import RequestProject.Vasiu.StandardModularGenericDeckCovering
import RequestProject.Vasiu.StandardModularBoundaryDeckQuotient

/-!
# The boundary's toric-target-to-adjoint functoriality is a topological deck
torsor

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2)–(3): the adjoint replacement and the
  toric-part replacement; their composite is the degree-two quotient of the
  fine level-three cover by the deck involution.
* `De2, Cor. 5.4` and `Va3_src/Va3_2003.tex`, §2.4: Deligne functoriality of
  generic Shimura varieties along a finite map of quadruples.

## What is proved here

This file mirrors `StandardModularBoundaryDeckQuotient` for the *topological*
torsor property `TwoGraphsCover` instead of the categorical quotient property:
the three bookkeeping layers of the boundary only compose with isomorphisms and
substitute equal reflex primes, so the covering property of
`StandardModularGenericDeckCovering.twoGraphsCover_targetToAdjoint` transports
through them unchanged.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularBoundaryDeckCovering

open AlgebraicGeometry CategoryTheory Limits
open VasiuICM.FiniteGroupQuotient
open ModularCurveLiteralSemantics
open StandardModularExactGenericPackage StandardModularActualGenericBoundary
open StandardModularFixedModelBoundary
open StandardModularDeckTargetAction StandardModularGenericDeckCovering
open StandardModularVa3FullHecke
open StandardModularVa3ComponentAction
open StandardModularCoverNormalizationTrivial

/-! ## 1. The three bookkeeping transports -/

/-- Transport of the covering property along an equality of reflex-prime base
maps. -/
theorem twoGraphsCover_transportBaseChangeMap {E F : ReflexNumberField}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (F' : GenericShimuraBaseChangeMap X Y b)
    {tau : Y.carrier ⟶ Y.carrier} (h : TwoGraphsCover F'.hom tau) :
    TwoGraphsCover (transportBaseChangeMap hb F').hom tau := by
  subst hb
  exact h

/-- Deligne functoriality built from an actual morphism over one base only
postcomposes that morphism with an isomorphism, so it inherits the covering
property. -/
theorem twoGraphsCover_morphismBaseChangeMap {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (phi : B.carrier ⟶ A.carrier)
    (hphi : phi ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom phi)
    {tau : B.carrier ⟶ B.carrier} (h : TwoGraphsCover phi tau) :
    TwoGraphsCover (morphismBaseChangeMap A B phi hphi hint).hom tau := by
  haveI : IsIso (pullback.fst A.structureMorphism
      (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
  rw [morphismBaseChangeMap_hom_eq A B phi hphi hint]
  exact h.comp_iso (asIso (pullback.fst A.structureMorphism
    (𝟙 (ICMGeometry.genericBase v.localRing)))).symm

/-- The family-level functoriality morphism inherits the covering property of
the family's own comparison morphism. -/
theorem twoGraphsCover_familyBaseChangeMap {E : ReflexNumberField}
    (P : (u : ReflexPrimeDatum E) → GSVMapFamily E u) (X Y : boundary.Datum)
    (hallow : DatumMapAllowed Y X)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w)
    {tau : ((P w).obj Y).carrier ⟶ ((P w).obj Y).carrier}
    (hq : TwoGraphsCover ((P w).map Y X hallow) tau) :
    TwoGraphsCover (familyBaseChangeMap P X Y hallow h hlo).hom tau := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  rw [familyBaseChangeMap]
  exact twoGraphsCover_transportBaseChangeMap _ _
    (twoGraphsCover_morphismBaseChangeMap ((P v).obj X) ((P v).obj Y)
      ((P v).map Y X hallow) ((P v).map_over Y X hallow) ((P v).map_integral Y X hallow) hq)

/-! ## 2. The boundary statement at the actual modular package -/

variable {p : ℕ} {hp : p.Prime}

/-- **The boundary's toric-target-to-adjoint comparison is a topological deck
torsor** at the actual modular production index. -/
theorem twoGraphsCover_finiteMapFunctoriality_hom (hp5 : 5 ≤ p)
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.target) (.adjoint) H₁ H₂
      (basePrime p hp) v₂) :
    TwoGraphsCover
      ((actualModularBoundary (exactModularGenericPackage p hp hp5)).finiteMapFunctoriality
        f).hom
      ((gsvAutCongr (actualModularBoundary_target (exactModularGenericPackage p hp hp5)
          G₁ H₁)).symm
        (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)))).toHom := by
  refine twoGraphsCover_familyBaseChangeMap (fun u => familyAt (exactModularGenericPackage p hp hp5)
    _ u) (.adjoint) (.target) _ _ _ ?_
  have key : ∀ (Fam : GSVMapFamily (boundary.reflexField (.adjoint)) (basePrime p hp)),
      Fam = packageFamily (exactModularGenericPackage p hp hp5) →
      ∀ (hT : Fam.obj (.target) =
          (exactModularGenericPackage p hp hp5).targetObject)
        (hallow : DatumMapAllowed (.target) (.adjoint)),
        TwoGraphsCover (Fam.map (.target) (.adjoint) hallow)
          ((gsvAutCongr hT).symm
            (deckTargetAction p hp hp5 (Multiplicative.ofAdd (1 : ZMod 2)))).toHom := by
    rintro Fam rfl hT hallow
    have hTrfl : hT = rfl := Subsingleton.elim _ _
    subst hTrfl
    exact twoGraphsCover_targetToAdjoint p hp hp5
  exact key _ (familyAt_base (exactModularGenericPackage p hp hp5)) _ _

end StandardModularBoundaryDeckCovering
end VasiuICM
