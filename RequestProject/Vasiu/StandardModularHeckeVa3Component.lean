import RequestProject.Vasiu.StandardModularVa3GenericBoundaryComponent
import RequestProject.Vasiu.StandardModularHeckeProduction

/-!
# Va3 6.2.3's fields `C` and `I` at the source-faithful modular production

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712 (the component step) and line
  664 (`K₀ = W(𝔽)[1/p]`).
* `Va3_src/Va3_2003.tex`, 3.2.3 1), 2), 6) — the integral canonical model is the
  full prime-to-`p` object `𝓜`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up`, component step.

`StandardModularVa3GenericBoundaryComponent` constructs Va3's fields `C` and `I`
for any modular boundary carrying a `ModularGenericPresentation`.  This module

1. exhibits such a presentation at the **fixed** modular boundary
   (`fixedBoundaryPresentation`), so the abstraction is not vacuous and the
   results of `StandardModularVa3K0ClauseAtFixedBoundary` and
   `StandardModularVa3SourceIntegralComponent` are recovered as instances; and
2. reindexes both fields to the boundary of the **full prime-to-`p`
   Hecke-equivariant integral canonical model**
   (`StandardModularHeckePrimeToPModel.ModularPrimeToPICM`), which is the
   boundary of the source-faithful production
   `StandardModularHeckeProduction.heckeModularTransferData`.

At the prime-to-`p` production the remaining inputs are exactly the two
properties of the generic object that Va3 uses and that no finite-level
computation can supply: that the generic fibre of `𝓜` is a connected
`ℚ`-scheme, and that the source's `K₀`-level clause holds for it
(`GenericObjectPresentation`), together with connectedness of `𝓜` itself.
Nothing else is assumed: the component `C`, the matching cover component, the
comparison isomorphism, the comparison base `K₀`, the integral component
`C''_p` and both of its generic-fibre identifications are constructed.

**Status after the actual-boundary round.**  Item 1 and the general machinery of
item 2 are live; the specializations of item 2 to the *index-blind* boundary
(`connectedSpace_heckeCoverModel`, `surjective_heckeCoverModel`,
`heckeVa3ComponentComparison`, `heckeVa3SourceIntegralComponent`,
`heckeVa3SourceFaithfulFlatness`, `heckeVa3SourceDataProducerExactCI`) are
commented out below: they rest on the collapse of the three generic indices into
one object, which the actual objects refute.  Their source-faithful replacements
are in `StandardModularActualProduction`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace StandardModularHeckeVa3Component

open ModularCurveLiteralSemantics StandardModularVa3ComparisonBase
open StandardModularFixedModelBoundary
open StandardModularFixedGenericK0Components StandardModularVa3K0Clause
open StandardModularGenericBoundary StandardModularHeckePrimeToPModel
open StandardModularHeckeProduction
open StandardModularVa3GenericBoundaryComponent

/-! ## 1. The fixed modular boundary carries a presentation -/

variable (p : ℕ) (hp : p.Prime) [Fact p.Prime]

/-- **The fixed modular boundary carries a modular generic presentation.**

Its common generic object is the fine level-three modular scheme over `Spec ℚ`;
connectedness is the domain property of the level-three coordinate ring, the
`K₀` clause is
`StandardModularVa3K0ComponentConnectedness.geometrically_connectedSpace_component_baseChange_K0`,
and Deligne functoriality is an isomorphism because all modular reflex primes
coincide.  In particular `ModularGenericPresentation` is inhabited. -/
def fixedBoundaryPresentation (hp3 : p ≠ 3) :
    ModularGenericPresentation p hp (modularModelGeometryBoundary p hp) where
  W _ := Spec (CommRingCat.of StandardModularFineLevelThreeScheme.CoordinateRing)
  wq _ := Spec.map (CommRingCat.ofHom (algebraMap ℚ
    StandardModularFineLevelThreeScheme.CoordinateRing))
  connectedW _ := connectedSpace_Spec_of_isDomain _
  k0 := by
    intro _ _ Y incl hincl pt hrange
    exact geometrically_connectedSpace_component_baseChange_K0 hp3 incl pt hrange
  exists_iso := fun _ _ _ v hv => exists_iso_modularGeneric p hp v hv

/-! ## 2. Presentations of a generic object, and of the boundary it defines -/

/-- **A presentation of a modular generic object.**

Informal source: the two properties of `Sh_H(G,X)` that Va3's Lemma 6.2.3 uses
in its component step — that it is connected, and that after base change to
`K₀ = W(𝔽)[1/p]` each of its connected components is geometrically connected.
They are recorded here relative to an identification of the generic object with
a scheme `W` over `Spec ℚ`. -/
structure GenericObjectPresentation
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)) where
  /-- The generic object viewed over `Spec ℚ`. -/
  W : Scheme.{0}
  /-- Its structure morphism over `Spec ℚ`. -/
  wq : W ⟶ Spec (CommRingCat.of ℚ)
  /-- The identification of the generic object with `W`. -/
  iso : V.carrier ≅ W
  /-- The identification is one of `ℚ`-schemes. -/
  isoOver : V.structureMorphism ≫ (genericBaseRatIso p hp).hom = iso.hom ≫ wq
  /-- The generic object is connected. -/
  connectedW : ConnectedSpace W
  /-- **Va3 6.2.3's `K₀` clause** for the generic object. -/
  k0 : ∀ {Y : Scheme.{0}} (incl : Y ⟶ pullback wq
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))))),
      IsOpenImmersion incl → ∀ pt : Y,
        Set.range incl.base = connectedComponent (incl.base pt) →
        geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
          (incl ≫ pullback.snd wq
            (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p)))))

/-- **The boundary attached to a presented generic object carries a modular
generic presentation.**

The level-blind interpretation `StandardModularGenericBoundary.boundaryOfGeneric`
attaches `V` at every group, level and datum index over the modular reflex
prime, and its Deligne functoriality is an isomorphism
(`boundaryOfGeneric_functoriality_hom_isIso`). -/
def boundaryPresentation
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (hV : V.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
    (Q : GenericObjectPresentation p hp V) :
    ModularGenericPresentation p hp (boundaryOfGeneric p hp V hV) where
  W _ := Q.W
  wq _ := Q.wq
  connectedW _ := Q.connectedW
  k0 _ _ := Q.k0
  exists_iso := by
    intro G H X v hv
    subst hv
    rw [boundaryOfGeneric_genericShimuraVariety_base p hp V hV G H X]
    exact ⟨Q.iso, genericBaseRatIso p hp, Q.isoOver⟩

/-- **`GenericObjectPresentation` is inhabited.**

The fine level-three modular generic object has one: it *is* `Spec` of the
level-three coordinate ring over `Spec ℚ`, that ring is a domain, and the
source's `K₀` clause for it is
`StandardModularVa3ComparisonBase.geometrically_connectedSpace_component_baseChange_K0`.
So the hypotheses imposed on the generic object of the prime-to-`p` model are
satisfiable, and are exactly the two properties Va3's component step uses. -/
def levelThreeGenericObjectPresentation (hp3 : p ≠ 3) :
    GenericObjectPresentation p hp
      (StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety p hp
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) where
  W := Spec (CommRingCat.of StandardModularFineLevelThreeScheme.CoordinateRing)
  wq := Spec.map (CommRingCat.ofHom (algebraMap ℚ
    StandardModularFineLevelThreeScheme.CoordinateRing))
  iso := Iso.refl _
  isoOver := by
    rw [Iso.refl_hom, Category.id_comp]
    exact fixedGenericStructureMorphism_comp_genericBaseRatIso p hp
  connectedW := connectedSpace_Spec_of_isDomain _
  k0 := by
    intro Y incl hincl pt hrange
    exact geometrically_connectedSpace_component_baseChange_K0 hp3 incl pt hrange

/-! ## 3. The fields `C` and `I` at the source-faithful modular production -/

variable {p hp}
variable (X : ModularSmoothPrimeToPICM p hp) (five_le_p : 5 ≤ p)

omit [Fact p.Prime] in
/-- The source-faithful production carrier sits at the modular reflex prime. -/
theorem heckeModularTransferData_basePrime :
    (heckeModularTransferData X five_le_p).basePrime = basePrime p hp := rfl

/- **Retired at the actual-boundary round.**  The four declarations below —
connectedness and surjectivity of the Hodge-cover model, and Va3 6.2.3's fields
`C`, `I`, `SFF` — were specializations to the *index-blind* boundary
`boundaryOfGeneric`, where one generic object is attached to the Hodge-cover,
adjoint and toric-target indices and the normalization morphism is therefore an
isomorphism onto `𝓜`.  That collapse is refuted by the actual generic objects
(`StandardModularActualGenericBoundary.actualModularBoundary_coverToAdjoint_not_isIso`),
so the conclusions are retained only in their source-faithful form at the
corrected production datum
(`StandardModularActualProduction.ActualModularProductionInput.va3ComponentComparisonC`,
`va3SourceIntegralComponentI`, `va3SourceIntegralComponent_faithfullyFlat`,
`connectedSpace_coverModel`).  The general machinery they used
(`boundaryPresentation`, `va3ComponentComparison`, `sourceIntegralComponent`)
is unchanged and still live.

omit [Fact p.Prime] in
/-- **The Hodge-cover model of the source-faithful production is connected
whenever the full prime-to-`p` model is.**

The cover model is Va3 6.1.2's relative normalization, and at this boundary the
normalization morphism is an isomorphism onto `𝓜`
(`StandardModularGenericBoundary.isIso_coverNormalizationMorphism`, which needs
only smoothness of the base model). -/
theorem connectedSpace_heckeCoverModel [ConnectedSpace X.model.carrier] :
    ConnectedSpace (heckeModularTransferData X five_le_p).coverModel.carrier := by
  haveI := isIso_coverNormalizationMorphism p hp X.genericObject X.genericObject_testClass
    five_le_p X.model (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _)
  exact connectedSpace_of_schemeIso
    (asIso (coverNormalizationMorphism
      (boundaryOfGeneric p hp X.genericObject X.genericObject_testClass) five_le_p X.model
      (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _))).symm

/-- **Va3 Lemma 6.2.3's field `C` at the source-faithful modular production.**

Informal source: Va3, Lemma 6.2.3, line 4712.  This is
`StandardModularVa3GenericBoundaryComponent.va3ComponentComparison` at the
transfer carrier of the prime-to-`p` Hecke-equivariant integral canonical model.
The chosen component is the whole generic object, the matching cover component
and the comparison isomorphism are constructed, the comparison base is
`K₀ = Frac(W(𝔽̄_p))`, and the source's `K₀`-level clause is supplied by the
presentation of the generic object.  No level-three computation and no
extension property of a finite level is used. -/
def heckeVa3ComponentComparison
    (Q : GenericObjectPresentation p hp X.genericObject) :
    Va3GenericComponentComparison (heckeModularTransferData X five_le_p)
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
        (heckeModularTransferData X five_le_p)) :=
  va3ComponentComparison
    (boundaryPresentation p hp X.genericObject X.genericObject_testClass Q)
    (heckeModularTransferData X five_le_p)
    (heckeModularTransferData_basePrime X five_le_p)
    (show (Datum.cover : boundary.Datum) ≠ .adjoint by decide)
    (boundaryOfGeneric_functoriality_hom_isIso p hp X.genericObject
      X.genericObject_testClass _)

/-- **Va3 Lemma 6.2.3's field `I` at the source-faithful modular production.**

Informal source: Va3, Lemma 6.2.3, the integral component `C''_p` of the
auxiliary integral canonical model over `Spec E_(p)`, with the identification of
its generic fibre with the selected Shimura component.  Both the component and
the two identifications are constructed; the only hypotheses are connectedness
of the full prime-to-`p` model and the presentation of its generic object. -/
def heckeVa3SourceIntegralComponent [ConnectedSpace X.model.carrier]
    (Q : GenericObjectPresentation p hp X.genericObject) :
    Va3SourceIntegralComponent (heckeModularTransferData X five_le_p)
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
        (heckeModularTransferData X five_le_p))
      (heckeVa3ComponentComparison X five_le_p Q) :=
  haveI := connectedSpace_heckeCoverModel X five_le_p
  sourceIntegralComponent
    (boundaryPresentation p hp X.genericObject X.genericObject_testClass Q)
    (heckeModularTransferData X five_le_p)
    (heckeModularTransferData_basePrime X five_le_p) _

omit [Fact p.Prime] in
/-- **The Hodge-cover model of the source-faithful production is surjective over
`Spec O_(v)`.**

It is Va3 6.1.2's relative normalization, which at this boundary is isomorphic
to the full prime-to-`p` model `𝓜`, and [Va3, 3.2.3 1)] gives surjectivity of
`𝓜 → Spec O_(v)`. -/
theorem surjective_heckeCoverModel :
    Surjective (heckeModularTransferData X five_le_p).coverModel.structureMorphism := by
  haveI := isIso_coverNormalizationMorphism p hp X.genericObject X.genericObject_testClass
    five_le_p X.model (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _)
  haveI := X.model_surjective
  exact inferInstanceAs (Surjective
    (coverNormalizationMorphism
      (boundaryOfGeneric p hp X.genericObject X.genericObject_testClass) five_le_p X.model
      (X.heckeBoundary_baseModel_isICM X.model_smooth _ _ _) ≫ X.model.structureMorphism))

/-- **Va3 Lemma 6.2.3's field `SFF` at the source-faithful modular
production**: the constructed integral component is faithfully flat over the
reflex-prime discrete valuation ring. -/
theorem heckeVa3SourceFaithfulFlatness [ConnectedSpace X.model.carrier]
    (Q : GenericObjectPresentation p hp X.genericObject) :
    Va3EffectiveGaloisComponentDescent.Va3SelectedSourceComponentFaithfulFlatness
      (heckeVa3SourceIntegralComponent X five_le_p Q) :=
  haveI := connectedSpace_heckeCoverModel X five_le_p
  sourceIntegralComponent_faithfullyFlat
    (boundaryPresentation p hp X.genericObject X.genericObject_testClass Q)
    (heckeModularTransferData X five_le_p)
    (heckeModularTransferData_basePrime X five_le_p)
    (surjective_heckeCoverModel X five_le_p) _

-/
/-- **Va3 Lemma 6.2.3's field `A` at the source-faithful modular production.**

The healthy-base-change package at the (trivial) reflex-generated Galois base.
Its three hypotheses hold at this boundary: the boundary interprets healthy
regularity by the smooth test class at every index, and the modular arithmetic
base map is an isomorphism, hence smooth. -/
def heckeVa3SourceExtensionData :
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
      (heckeModularTransferData X five_le_p)).SourceExtensionData :=
  trivialGaloisBase_sourceExtensionData (heckeModularTransferData X five_le_p)
    ((boundaryOfGeneric p hp X.genericObject
      X.genericObject_testClass).genericShimuraVariety_testClass _ _ _ _ _)
    ((boundaryOfGeneric p hp X.genericObject
      X.genericObject_testClass).genericShimuraVariety_testClass _ _ _ _ _)
    (by
      haveI := StandardModularVa3Arithmetic.arithmeticBaseMap_isIso
        (heckeModularTransferData X five_le_p)
      infer_instance)
    (heckeModularTransferData_coverEP X five_le_p)

/- **Retired at the actual-boundary round.**  The producer below fed the
collapsed-boundary `C` and `I` into Va3 6.2.3's source package; the live
producer with six internal fields is
`StandardModularActualProduction.ActualModularProductionInput.va3SourceDataProducer`,
at the corrected production datum over `actualModularBoundary`.

/-- **The Va3 6.2.3 source-data producer at the source-faithful modular
production, with `C` and `I` supplied internally.**

At this index the fields `E`, `A`, `C`, `I`, `hrestrict` and `hp2` of
`Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData` are all constructed;
the field `SFF` is the theorem `heckeVa3SourceFaithfulFlatness`, which a caller
passes in the corresponding argument slot.  The remaining arguments are Va3's
descent, stabilizer, compact-quotient and pro-étale packages. -/
def heckeVa3SourceDataProducerExactCI [ConnectedSpace X.model.carrier]
    (Q : GenericObjectPresentation p hp X.genericObject) :=
  StandardModularVa3SourceFields.modularVa3Lemma623SourceData
    (heckeModularTransferData X five_le_p) five_le_p
    (heckeModularTransferData_baseEP X five_le_p)
    (heckeVa3ComponentComparison X five_le_p Q)
    (heckeVa3SourceIntegralComponent X five_le_p Q)
    (heckeVa3SourceExtensionData X five_le_p)
-/

end StandardModularHeckeVa3Component
end VasiuICM
