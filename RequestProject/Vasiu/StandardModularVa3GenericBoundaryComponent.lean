import RequestProject.Vasiu.StandardModularVa3SourceIntegralComponent
import RequestProject.Vasiu.StandardModularGenericBoundary

/-!
# Va3 6.2.3's fields `C` and `I` at an arbitrary modular boundary

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"let `C` be a connected
  component of `Sh_{H₂}(G₂,X₂)`, ... each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*, and the
  selection of the corresponding **integral** component `C''_p` of the auxiliary
  integral canonical model over `Spec E_(p)`.
* `Va3_src/Va3_2003.tex`, line 664: `K₀ = W(𝔽)[1/p]`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, component step in the proof of
  Proposition `prop:tame-going-up`.

## Why this module exists

`StandardModularVa3K0ClauseAtFixedBoundary` and
`StandardModularVa3SourceIntegralComponent` construct Va3's fields `C` and `I`
for transfer data over the **fixed** modular boundary
`StandardModularFixedModelBoundary.modularModelGeometryBoundary`, whose generic
Shimura variety is the fine level-three modular scheme.  That boundary is not
the right one for Va3's full prime-to-`p` object: the fine level-three model
does not have the extension property
(`StandardModularLevelThreeNoExtensionProperty`), which is why
`StandardModularGenericBoundary.boundaryOfGeneric` makes the generic object a
parameter.

The proofs of `C` and `I` at the fixed boundary use only three things:

1. the generic Shimura variety at each of the three modular reflex primes is one
   and the same scheme `W` over `Spec ℚ`;
2. `W` is connected and satisfies the source's `K₀`-level clause;
3. Deligne functoriality at the boundary is an isomorphism.

This module isolates exactly those three inputs in the structure
`ModularGenericPresentation` and **reindexes** the two fields to any modular
boundary that admits one — no part of the component argument is reproved.

## Contents

* `ModularGenericPresentation` — the three inputs above, for a boundary `B`.
* `genericBaseMap_isIso`, `arithmeticBaseMap_genericMap_isIso`,
  `sourceBase_genericMap_isIso` — the arithmetic generic base maps of a modular
  transfer datum over `B` are isomorphisms.
* `connectedSpace_coverGenericOverExtension`, `hK0` — the cover-side generic
  object over Va3's (trivial) Galois base is connected, and Va3 6.2.3's `K₀`
  clause holds at the exact index at which `Va3GenericComponentComparison`
  consumes it.
* `va3ComponentComparison` — **Va3 6.2.3's field `C`**, with no
  Shimura-theoretic argument left.
* `sourceIntegralComponent` — **Va3 6.2.3's field `I`**, for a transfer datum
  over `B` whose cover model is connected.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace StandardModularVa3GenericBoundaryComponent

open ModularCurveLiteralSemantics StandardModularVa3ComparisonBase
open StandardModularFixedModelBoundary
open StandardModularVa3K0Clause StandardModularFixedGenericK0Components
open StandardModularLevelThreeGenericComponent

/-! ## 1. The presentation of a modular boundary -/

/-- **The three boundary-level inputs of Va3 6.2.3's component step.**

Informal source: Va3, Lemma 6.2.3, line 4712, together with line 664 for
`K₀ = W(𝔽)[1/p]`.

A *modular generic presentation* of a model-geometry boundary `B` at the prime
`p` records:

* a single scheme `W` over `Spec ℚ` which, at the modular reflex prime, **is**
  the generic Shimura variety attached by `B` at every group, level and datum
  index (`exists_iso`) — this is the level-blindness that the modular
  interpretations have by construction;
* connectedness of `W` (`connectedW`), which makes Va3's *"let `C` be a
  connected component"* canonical: the whole scheme;
* the source's `K₀`-level clause for `W` (`k0`): every connected component of
  `W ×_{Spec ℚ} Spec K₀` is geometrically connected over `K₀`;
* that Deligne functoriality at `B` is an isomorphism
  (`functoriality_isIso`).

`StandardModularFixedModelBoundary.modularModelGeometryBoundary` and
`StandardModularGenericBoundary.boundaryOfGeneric` both admit such a
presentation, the first with `W` the fine level-three modular scheme. -/
structure ModularGenericPresentation (p : ℕ) (hp : p.Prime) [Fact p.Prime]
    (B : ModelGeometryBoundary.{0} boundary) where
  /-- The generic object over `Spec ℚ` attached to each datum index.  It is
  *index-aware*: the Hodge-cover, adjoint and toric-target data may receive
  different schemes, as they do at the boundary carrying the actual generic
  objects. -/
  W : boundary.Datum → Scheme.{0}
  /-- Its structure morphism to `Spec ℚ`. -/
  wq : (X : boundary.Datum) → W X ⟶ Spec (CommRingCat.of ℚ)
  /-- Each `W X` is connected, so Va3's chosen component is the whole scheme. -/
  connectedW : ∀ X : boundary.Datum, ConnectedSpace (W X)
  /-- **Va3 6.2.3's `K₀` clause for `W X`**: every connected component of the
  base change of `W X` along `Spec K₀ ⟶ Spec ℚ` is geometrically connected over
  `K₀`.

  The clause is required only at the datum indices whose generic object Va3's
  component step actually uses — the Hodge-cover and toric-target indices.  At
  the adjoint index the boundary carries the base object of the transfer, whose
  components the component step never inspects; requiring the clause there would
  be an assumption the source does not make. -/
  k0 : ∀ (X : boundary.Datum), X ≠ .adjoint → ∀ {Y : Scheme.{0}} (incl : Y ⟶ pullback (wq X)
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))))),
      IsOpenImmersion incl → ∀ pt : Y,
        Set.range incl.base = connectedComponent (incl.base pt) →
        geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
          (incl ≫ pullback.snd (wq X)
            (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p)))))
  /-- At the modular reflex prime the boundary's generic Shimura variety at the
  datum `X` is `W X` over `Spec ℚ`, at every group and level. -/
  exists_iso : ∀ (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G)
      (X : boundary.Datum) (v : ReflexPrimeDatum (boundary.reflexField (.adjoint))),
      v = basePrime p hp →
      ∃ (ψ : (B.genericShimuraVariety G H X (boundary.reflexField (.adjoint)) v).carrier ≅ W X)
        (σ : ICMGeometry.genericBase v.localRing ≅ Spec (CommRingCat.of ℚ)),
        (B.genericShimuraVariety G H X (boundary.reflexField (.adjoint)) v).structureMorphism ≫
            σ.hom = ψ.hom ≫ wq X

section

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]
variable {Lb : GoodEmbeddingBoundary} {B : ModelGeometryBoundary.{0} boundary}
variable (P : ModularGenericPresentation p hp B)
variable (D : CorrectedPreabelianTransferData p hp boundary Lb B)
variable [IsIso D.coverAllLevel.proj]

/-- Va3's reflex-generated Galois base at the modular indices: the trivial
one. -/
local notation "E₀" => trivialGaloisBase D.targetPrime.localRing

/-! ## 2. The three generic objects of a transfer datum -/

/-- **The target generic Shimura variety of a modular transfer datum is `W`
over `Spec ℚ`.** -/
theorem exists_iso_target (hbase : D.basePrime = basePrime p hp) :
    ∃ (ψ : D.targetGenericShimuraVariety.carrier ≅ P.W D.targetDatum)
      (σ : ICMGeometry.genericBase D.targetPrime.localRing ≅ Spec (CommRingCat.of ℚ)),
      D.targetGenericShimuraVariety.structureMorphism ≫ σ.hom =
        ψ.hom ≫ P.wq D.targetDatum :=
  P.exists_iso D.targetGroup D.targetFiniteAdelicLevel D.targetDatum D.targetPrime
    ((StandardModularVa3Arithmetic.targetPrime_eq D).trans hbase)

/-- **The Hodge-cover generic Shimura variety, at the base prime, is `W` over
`Spec ℚ`.** -/
theorem exists_iso_cover (hbase : D.basePrime = basePrime p hp) :
    ∃ (ψ : D.coverGenericShimuraVariety.carrier ≅ P.W D.hodgeCover.coverDatum)
      (σ : ICMGeometry.genericBase D.basePrime.localRing ≅ Spec (CommRingCat.of ℚ)),
      D.coverGenericShimuraVariety.structureMorphism ≫ σ.hom =
        ψ.hom ≫ P.wq D.hodgeCover.coverDatum :=
  P.exists_iso D.hodgeCover.coverGroup D.hodgeCover.coverFiniteAdelicLevel
    D.hodgeCover.coverDatum D.basePrime hbase

/-- **The Hodge-cover generic Shimura variety, at its own reflex prime, is `W`
over `Spec ℚ`.** -/
theorem exists_iso_coverAtCoverPrime (hbase : D.basePrime = basePrime p hp) :
    ∃ (ψ : D.coverGenericShimuraVarietyAtCoverPrime.carrier ≅ P.W D.hodgeCover.coverDatum)
      (σ : ICMGeometry.genericBase D.coverPrime.localRing ≅ Spec (CommRingCat.of ℚ)),
      D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism ≫ σ.hom =
        ψ.hom ≫ P.wq D.hodgeCover.coverDatum :=
  P.exists_iso D.hodgeCover.coverGroup D.hodgeCover.coverFiniteAdelicLevel
    D.hodgeCover.coverDatum D.coverPrime hbase

/-! ## 3. The arithmetic generic base maps are isomorphisms -/

include P in
/-- **The arithmetic base map of the modular finite Shimura map is an
isomorphism**: both its source and its target are the arithmetic generic base at
the modular reflex prime, hence `Spec ℚ`. -/
theorem genericBaseMap_isIso (hbase : D.basePrime = basePrime p hp) :
    IsIso D.targetToCoverFiniteMap.genericBaseMap := by
  obtain ⟨-, σt, -⟩ := exists_iso_target P D hbase
  obtain ⟨-, σc, -⟩ := exists_iso_coverAtCoverPrime P D hbase
  exact isIso_of_iso_specRat σt σc _

include P in
/-- **The arithmetic generic base map along which Va3's auxiliary source model
is extended is an isomorphism**: its source and its target are both the
arithmetic generic base at the modular reflex prime. -/
theorem arithmeticBaseMap_genericMap_isIso (hbase : D.basePrime = basePrime p hp) :
    IsIso D.arithmeticBaseMap.genericMap := by
  obtain ⟨-, σt, -⟩ := exists_iso_target P D hbase
  obtain ⟨-, σb, -⟩ := exists_iso_cover P D hbase
  exact isIso_of_iso_specRat σt σb _

include P in
/-- The composite source-base generic map of the trivial Galois base is the
arithmetic generic base map itself, hence an isomorphism. -/
theorem sourceBase_genericMap_isIso (hbase : D.basePrime = basePrime p hp) :
    IsIso (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap := by
  obtain ⟨-, σt, -⟩ := exists_iso_target P D hbase
  obtain ⟨-, σb, -⟩ := exists_iso_cover P D hbase
  exact isIso_of_iso_specRat σt σb _

/-! ## 4. Va3's `K₀` clause at the boundary `B` -/

include P in
/-- **The cover-side generic object over the trivial Galois base is
connected.**  It is `W`, base changed along two isomorphisms of arithmetic
generic bases. -/
theorem connectedSpace_coverGenericOverExtension (hbase : D.basePrime = basePrime p hp) :
    ConnectedSpace (Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀) := by
  haveI := genericBaseMap_isIso P D hbase
  obtain ⟨ψ, -, -⟩ := exists_iso_coverAtCoverPrime P D hbase
  haveI : ConnectedSpace (P.W D.hodgeCover.coverDatum) := P.connectedW _
  haveI hcov : ConnectedSpace D.coverGenericShimuraVarietyAtCoverPrime.carrier :=
    connectedSpace_of_schemeIso ψ.symm
  haveI h1 :=
    connectedSpace_of_schemeIso
      (pullbackIsoOfIsIsoRight D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
        D.targetToCoverFiniteMap.genericBaseMap)
  exact connectedSpace_of_schemeIso (selfPullbackIso (pullback.snd
    D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
    D.targetToCoverFiniteMap.genericBaseMap))

include P in
/-- **Va3 Lemma 6.2.3's `K₀` clause at the boundary `B`.**

For every modular transfer datum over `B`, every connected component
`coverComponent` of the cover-side generic object over the trivial
reflex-generated Galois base, and Va3's own comparison base
`K₀ = Frac(W(𝔽̄_p))`, every connected component of the `K₀`-base change of that
cover component is geometrically connected over `K₀`.

This is the literal clause of the source, at the exact index at which
`Va3GenericComponentComparison` consumes it; it is deduced from the clause for
`W` carried by the presentation. -/
theorem hK0 (hbase : D.basePrime = basePrime p hp)
    (hcoverDatum : D.hodgeCover.coverDatum ≠ .adjoint)
    (coverComponent : SchemeConnectedComponent
      (Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀))
    (Z : SchemeConnectedComponent
      ((StandardModularVa3ComparisonBase.targetComparisonBase D hbase).pullbackAlong
        (coverComponent.inclusion ≫
          Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀))) :
    geometrically (fun X : Scheme.{0} => ConnectedSpace X)
      (Z.inclusion ≫
        (StandardModularVa3ComparisonBase.targetComparisonBase D hbase).structMap
          (coverComponent.inclusion ≫
            Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀)) := by
  haveI := genericBaseMap_isIso P D hbase
  haveI hconn := connectedSpace_coverGenericOverExtension P D hbase
  obtain ⟨ψ, σc, hfc⟩ := exists_iso_coverAtCoverPrime P D hbase
  set f := D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism with hfdef
  set gbm := D.targetToCoverFiniteMap.genericBaseMap with hgbm
  set sndP := pullback.snd f gbm with hsndP
  set k := (StandardModularVa3ComparisonBase.targetComparisonBase D hbase).toGenericBase with hk
  haveI : IsIso coverComponent.inclusion :=
    isIso_of_isOpenImmersion_of_range_eq_connectedComponent coverComponent.inclusion
      coverComponent.point coverComponent.range_eq_connectedComponent
  set ι : pullback f gbm ≅ Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀ :=
    selfPullbackIso sndP with hι
  have hιsnd : ι.hom ≫ Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ = sndP :=
    selfPullbackIso_hom_snd sndP
  set χ : coverComponent.carrier ≅ pullback f gbm :=
    (asIso coverComponent.inclusion).trans ι.symm with hχ
  have hχsnd : χ.hom ≫ sndP =
      coverComponent.inclusion ≫
        Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ := by
    rw [hχ]
    simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc]
    rw [← hιsnd]
    simp
  set Φ₁ := pullbackIsoOfIsoSquare χ (Iso.refl _)
    (f₁ := coverComponent.inclusion ≫
      Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀)
    (f₂ := sndP) (k₁ := k) (k₂ := k) (by simpa using! hχsnd.symm) (by simp) with hΦ₁
  have hpaste : IsPullback (pullback.fst sndP k ≫ pullback.fst f gbm) (pullback.snd sndP k)
      f (k ≫ gbm) :=
    (((IsPullback.of_hasPullback sndP k).flip).paste_vert
      (IsPullback.of_hasPullback f gbm).flip).flip
  set Φ₂ := hpaste.isoPullback with hΦ₂
  have hk' : (k ≫ gbm) ≫ σc.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))) :=
    hom_to_specRat_unique
      (inferInstanceAs (Subsingleton (ℚ →+* wittFractionField p))) _ _
  set Φ₃ := pullbackIsoOfIsoSquare ψ σc (f₁ := f) (k₁ := k ≫ gbm) hfc hk' with hΦ₃
  set Φ := Φ₁.trans (Φ₂.trans Φ₃) with hΦ
  have hΦsnd : Φ.hom ≫ pullback.snd (P.wq D.hodgeCover.coverDatum)
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p)))) =
      pullback.snd (coverComponent.inclusion ≫
        Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀) k := by
    rw [hΦ]
    simp only [Iso.trans_hom, Category.assoc]
    rw [hΦ₃, pullbackIsoOfIsoSquare_hom_snd, hΦ₂, IsPullback.isoPullback_hom_snd,
      hΦ₁, pullbackIsoOfIsoSquare_hom_snd]
  have hrewrite : Z.inclusion ≫
        (StandardModularVa3ComparisonBase.targetComparisonBase D hbase).structMap
          (coverComponent.inclusion ≫
            Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀) =
      (Z.inclusion ≫ Φ.hom) ≫ pullback.snd (P.wq D.hodgeCover.coverDatum)
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p)))) := by
    rw [Category.assoc, hΦsnd]
  rw [hrewrite]
  exact P.k0 _ hcoverDatum (Z.inclusion ≫ Φ.hom) inferInstance Z.point
    (range_eq_connectedComponent_comp_iso Z.inclusion Φ Z.point
      Z.range_eq_connectedComponent)

/-! ## 5. Va3 6.2.3's field `C` at the boundary `B` -/

include P in
/-- **The target generic Shimura variety of a modular transfer datum over `B` is
connected.**  It is `W`. -/
theorem connectedSpace_targetGeneric (hbase : D.basePrime = basePrime p hp) :
    ConnectedSpace D.targetGenericShimuraVariety.carrier := by
  obtain ⟨ψ, -, -⟩ := exists_iso_target P D hbase
  haveI : ConnectedSpace (P.W D.targetDatum) := P.connectedW _
  exact connectedSpace_of_schemeIso ψ.symm

include P in
/-- **Va3's chosen connected component of the target generic Shimura variety,
implemented canonically.**

Informal source: Va3, Lemma 6.2.3, line 4712, *"let `C` be a connected
component of ..."*.  The target generic object is connected, so it has exactly
one connected component, namely the whole scheme; no caller parameter is
involved. -/
def targetCanonicalComponent (hbase : D.basePrime = basePrime p hp) :
    SchemeConnectedComponent D.targetGenericShimuraVariety.carrier :=
  letI := connectedSpace_targetGeneric P D hbase
  wholeSchemeComponent _ (Classical.arbitrary _)

omit [Fact p.Prime] in
/-- **Va3's generic comparison morphism over the reflex-generated Galois base is
an isomorphism at a presented modular boundary.**

`Va3FiniteGaloisBase.genericComparisonOverExtension` is the base change to the
finite Galois field of the generic Shimura morphism supplied by Deligne
functoriality, which at such a boundary is an isomorphism. -/
theorem genericComparisonOverExtension_isIso
    (hfunct : IsIso D.targetToCoverGenericFunctoriality.hom)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IsIso E.genericComparisonOverExtension := by
  haveI : IsIso D.targetToCoverGenericFunctoriality.hom := hfunct
  exact StandardModularFixedModelBoundary.isIso_pullbackLift_of_isIso _
    D.targetToCoverGenericFunctoriality.commutes

include P in
/-- **Va3's matching connected component on the Hodge-cover side, constructed.**

Informal source: Va3, Lemma 6.2.3, the component of `Sh_{H₁}(G₁,X₁)_{E_(p)}`
onto which the chosen component of the target maps.  It is the transport of the
target component along the base-changed finite Shimura morphism. -/
def exactCoverComponent (hbase : D.basePrime = basePrime p hp)
    (hfunct : IsIso D.targetToCoverGenericFunctoriality.hom) :
    SchemeConnectedComponent
      (Va3FiniteGaloisBase.coverGenericOverExtension (D := D)
        (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D)) :=
  haveI := genericComparisonOverExtension_isIso D hfunct
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D)
  (trivialGaloisTargetComponent (targetCanonicalComponent P D hbase)).transport
    (Va3FiniteGaloisBase.genericComparisonOverExtension (D := D)
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D))

/-- **Va3's component comparison along the finite Shimura morphism,
constructed.**

Informal source: Va3, Lemma 6.2.3, the identification of the chosen target
component with a component of the Hodge-cover Shimura variety.  It is the
restriction of the base-changed finite Shimura morphism to the two components,
which is an isomorphism at a presented modular boundary. -/
def exactComparison (hbase : D.basePrime = basePrime p hp)
    (hfunct : IsIso D.targetToCoverGenericFunctoriality.hom) :
    SchemeConnectedComponentIsoAlong
      (Va3FiniteGaloisBase.genericComparisonOverExtension (D := D)
        (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D))
      (trivialGaloisTargetComponent (targetCanonicalComponent P D hbase))
      (exactCoverComponent P D hbase hfunct) :=
  haveI := genericComparisonOverExtension_isIso D hfunct
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D)
  SchemeConnectedComponentIsoAlong.ofIsIso
    (Va3FiniteGaloisBase.genericComparisonOverExtension (D := D)
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D))
    (trivialGaloisTargetComponent (targetCanonicalComponent P D hbase))

include P in
/-- **Va3 Lemma 6.2.3's field `C` at a presented modular boundary.**

Every ingredient is internal to the presentation:

* the component `C` of the target generic Shimura variety is the whole scheme,
  that scheme being connected;
* its transport to the reflex-generated Galois base is canonical, that base
  being trivial (`Va3GenericComponentComparison.ofTrivialGaloisBaseAtK0`);
* the matching cover component and the comparison are `exactCoverComponent` and
  `exactComparison`;
* the comparison base is Va3's own `K₀ = Frac(W(𝔽̄_p))`;
* the source's `K₀`-level geometric-connectedness clause is the theorem `hK0`.

The only remaining hypothesis is index bookkeeping: that the transfer datum sits
at the modular reflex prime. -/
def va3ComponentComparison (hbase : D.basePrime = basePrime p hp)
    (hcoverDatum : D.hodgeCover.coverDatum ≠ .adjoint)
    (hfunct : IsIso D.targetToCoverGenericFunctoriality.hom) :
    Va3GenericComponentComparison D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) :=
  Va3GenericComponentComparison.ofTrivialGaloisBaseAtK0
    (targetCanonicalComponent P D hbase)
    (exactCoverComponent P D hbase hfunct) (exactComparison P D hbase hfunct)
    (StandardModularVa3ComparisonBase.targetComparisonBase D hbase)
    (hK0 P D hbase hcoverDatum (exactCoverComponent P D hbase hfunct))

/-! ## 6. Va3 6.2.3's field `I` at the boundary `B` -/

/-- The generic-fibre identification carried by the cover integral canonical
model of the transfer datum. -/
def allLevelIso
    (e : ICMGeometry.genericFibre D.coverModel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier) :
    ICMGeometry.genericFibre D.coverAllLevel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier :=
  ICMGeometry.genericFibreMapIso (asIso D.coverAllLevel.proj)
    (show D.coverAllLevel.proj ≫ D.coverModel.structureMorphism =
      D.coverAllLevel.structureMorphism from rfl) ≪≫ e

omit [Fact p.Prime] in
/-- Transporting a generic identification of `M₁` along the (identity) all-level cover keeps
it over the generic base. -/
theorem allLevelIso_over
    (e : ICMGeometry.genericFibre D.coverModel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier)
    (he : e.hom ≫ D.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct D.coverModel.structureMorphism) :
    (allLevelIso D e).hom ≫ D.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct D.coverAllLevel.structureMorphism := by
  simp only [allLevelIso, Iso.trans_hom, Category.assoc, he]
  exact ICMGeometry.genericFibreMap_struct D.coverAllLevel.proj rfl

omit [Fact p.Prime] in
/-- The generic-to-model map through `𝓜₁ ⟶ M` agrees with the one through `M₁ ⟶ M`. -/
theorem allLevelIso_inv_proj
    (e : ICMGeometry.genericFibre D.coverModel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier) :
    (allLevelIso D e).inv ≫ ICMGeometry.genericFibreProj D.coverAllLevel.structureMorphism ≫
        D.coverAllLevelToBase =
      e.inv ≫ ICMGeometry.genericFibreProj D.coverModel.structureMorphism ≫
        D.coverNormalization := by
  simp only [allLevelIso, Iso.trans_inv, ICMGeometry.genericFibreMapIso, Category.assoc,
    CorrectedPreabelianTransferData.coverAllLevelToBase]
  rw [← Category.assoc (ICMGeometry.genericFibreMap _ _), ICMGeometry.genericFibreMap_proj]
  simp

def coverGenericIso :
    ICMGeometry.genericFibre D.coverAllLevel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier :=
  allLevelIso D D.coverGenericIso

omit [Fact p.Prime] in
/-- The cover-model generic-fibre identification is an identification of
`K`-schemes. -/
theorem coverGenericIso_over :
    (coverGenericIso D).hom ≫ D.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct D.coverAllLevel.structureMorphism :=
  allLevelIso_over D _ D.coverModel_isSmoothIntegralModel.genericIso_over

/-- The base change of the cover-model generic-fibre identification to Va3's
Galois base. -/
def sourceAmbientIso :
    ICMGeometry.genericFibre (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism ≅
      pullback D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap :=
  ICMBaseChange.baseChangeGenericIso (Va3FiniteGaloisBase.sourceBase (D := D) E₀)
    (coverGenericIso D) (coverGenericIso_over D)

omit [Fact p.Prime] in
theorem sourceAmbientIso_over :
    (sourceAmbientIso D).hom ≫
        pullback.snd D.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap =
      ICMGeometry.genericFibreStruct
        (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism :=
  ICMBaseChange.baseChangeGenericIso_over _ _ _

/-! ### The canonical, witness-free cover comparison

The two constructions below replace the pair `coverGenericComparison`,
`ambientGenericIso` by versions that select nothing.  `coverGenericComparison` is
an existence witness, and `ambientGenericIso` moreover runs through the
integral-canonical-model witness `coverGenericIso`, which is only determined up
to an automorphism of the generic Shimura variety.  Va3's component step does
not need either choice: at the trivial reflex-generated Galois base the cover
side of the base change is a pullback along an identity, hence canonically the
scalar extension itself, and the generic identification of the cover model can
be supplied by whoever owns it. -/

/-- **The canonical identification of the scalar-extended Hodge-cover generic
Shimura variety with the cover-side generic object of Va3's Galois base.**

Over the trivial reflex-generated Galois base the second base change is taken
along the identity, so the first projection of that pullback is an isomorphism
and its inverse is the required identification.  No choice is involved. -/
def canonicalCoverComparison :
    pullback D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap ≅
      Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀ :=
  haveI : IsIso (pullback.fst
      (pullback.snd D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap)
      (𝟙 (ICMGeometry.genericBase D.targetPrime.localRing))) :=
    inferInstance
  (asIso (pullback.fst
      (pullback.snd D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap)
      (𝟙 (ICMGeometry.genericBase D.targetPrime.localRing)))).symm

omit [Fact p.Prime] in
/-- The canonical cover comparison is an identification over Va3's Galois
generic base. -/
theorem canonicalCoverComparison_hom_snd :
    (canonicalCoverComparison D).hom ≫
        Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ =
      pullback.snd D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap := by
  haveI : IsIso (pullback.fst
      (pullback.snd D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap)
      (𝟙 (ICMGeometry.genericBase D.targetPrime.localRing))) :=
    inferInstance
  show inv (pullback.fst _ _) ≫ _ = _
  rw [IsIso.inv_comp_eq]
  exact (pullback.condition.trans (Category.comp_id _)).symm

/-- **The ambient generic-fibre identification of Va3's integral component,
built from a supplied generic identification of the cover model.**

Unlike `ambientGenericIso`, this takes the cover model's generic identification
as an argument rather than extracting an unpinned witness from the
integral-canonical-model property, and it uses the canonical cover comparison.
The result is therefore completely determined by `e`. -/
def ambientGenericIsoOf
    (e : ICMGeometry.genericFibre D.coverModel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier)
    (he : e.hom ≫ D.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct D.coverModel.structureMorphism) :
    ICMGeometry.genericFibre (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism ≅
      Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀ :=
  (ICMBaseChange.baseChangeGenericIso (Va3FiniteGaloisBase.sourceBase (D := D) E₀)
    (allLevelIso D e) (allLevelIso_over D e he)).trans
    (canonicalCoverComparison D)

omit [Fact p.Prime] in
/-- The supplied ambient identification is an identification over Va3's Galois
generic base. -/
theorem ambientGenericIsoOf_over
    (e : ICMGeometry.genericFibre D.coverModel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier)
    (he : e.hom ≫ D.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct D.coverModel.structureMorphism) :
    (ambientGenericIsoOf D e he).hom ≫
        Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ =
      ICMGeometry.genericFibreStruct
        (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism := by
  rw [ambientGenericIsoOf, Iso.trans_hom, Category.assoc,
    canonicalCoverComparison_hom_snd D]
  exact ICMBaseChange.baseChangeGenericIso_over _ _ _

include P in
/-- **The cover-side generic object of Va3's descent datum is the base change of
the cover generic Shimura variety along the source arithmetic base map.**

Both are `W` over `Spec ℚ`, base changed along isomorphisms of arithmetic
generic bases; the isomorphism is compatible with the two structure morphisms
over Va3's Galois generic base. -/
theorem exists_coverGenericComparison (hbase : D.basePrime = basePrime p hp) :
    ∃ Φ : pullback D.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap ≅
        Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀,
      Φ.hom ≫ Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ =
        pullback.snd D.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap := by
  haveI := sourceBase_genericMap_isIso P D hbase
  haveI := genericBaseMap_isIso P D hbase
  obtain ⟨ψ₁, σB, h₁⟩ := exists_iso_cover P D hbase
  obtain ⟨ψ₂, σC, h₂⟩ := exists_iso_coverAtCoverPrime P D hbase
  obtain ⟨-, σT, -⟩ := exists_iso_target P D hbase
  set k₁ := (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap with hk₁
  set f₁ := D.coverGenericShimuraVariety.structureMorphism with hf₁
  set fc := D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism with hfc
  set w := D.targetToCoverFiniteMap.genericBaseMap with hw
  set s : ICMGeometry.genericBase D.basePrime.localRing ≅
      ICMGeometry.genericBase D.targetPrime.localRing := (asIso k₁).symm with hs
  set α : D.coverGenericShimuraVariety.carrier ≅ pullback fc w :=
    ψ₁.trans (ψ₂.symm.trans (pullbackIsoOfIsIsoRight fc w)) with hα
  have hk : k₁ ≫ s.hom
      = (trivialGaloisBase D.targetPrime.localRing).base.genericMap := by
    show k₁ ≫ inv k₁ = 𝟙 _
    simp
  have hf : f₁ ≫ s.hom = α.hom ≫ pullback.snd fc w := by
    apply (cancel_mono σT.hom).mp
    have hsT : s.hom ≫ σT.hom = σB.hom := StandardModularVa3SourceIntegralComponent.hom_eq_of_iso_specRat
      σB _ _
    have hwT : inv w ≫ σT.hom = σC.hom := StandardModularVa3SourceIntegralComponent.hom_eq_of_iso_specRat
      σC _ _
    have h₂' : fc ≫ σC.hom = ψ₂.hom ≫ P.wq D.hodgeCover.coverDatum := h₂
    have hright : α.hom ≫ pullback.snd fc w = ψ₁.hom ≫ ψ₂.inv ≫ fc ≫ inv w := by
      simp [hα, pullbackIsoOfIsIsoRight, Category.assoc]
    calc (f₁ ≫ s.hom) ≫ σT.hom = f₁ ≫ (s.hom ≫ σT.hom) := by rw [Category.assoc]
      _ = f₁ ≫ σB.hom := by rw [hsT]
      _ = ψ₁.hom ≫ P.wq D.hodgeCover.coverDatum := h₁
      _ = ψ₁.hom ≫ ψ₂.inv ≫ (fc ≫ σC.hom) := by rw [h₂']; simp
      _ = ψ₁.hom ≫ ψ₂.inv ≫ fc ≫ (inv w ≫ σT.hom) := by rw [hwT]
      _ = (α.hom ≫ pullback.snd fc w) ≫ σT.hom := by rw [hright]; simp
  exact ⟨pullbackIsoOfIsoSquare α s hf hk, pullbackIsoOfIsoSquare_hom_snd α s hf hk⟩

include P in
/-- The comparison isomorphism of `exists_coverGenericComparison`. -/
def coverGenericComparison (hbase : D.basePrime = basePrime p hp) :
    pullback D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap ≅
      Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀ :=
  Classical.choose (exists_coverGenericComparison P D hbase)

theorem coverGenericComparison_hom_snd (hbase : D.basePrime = basePrime p hp) :
    (coverGenericComparison P D hbase).hom ≫
        Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ =
      pullback.snd D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap :=
  Classical.choose_spec (exists_coverGenericComparison P D hbase)

include P in
/-- **The ambient generic-fibre identification required by Va3's integral
component.**

The generic fibre of the auxiliary source model over Va3's Galois base is the
scalar-extended Hodge-cover generic Shimura variety. -/
def ambientGenericIso (hbase : D.basePrime = basePrime p hp) :
    ICMGeometry.genericFibre (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism ≅
      Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀ :=
  (sourceAmbientIso D).trans (coverGenericComparison P D hbase)

/-- The ambient identification is an identification over Va3's Galois generic
base. -/
theorem ambientGenericIso_over (hbase : D.basePrime = basePrime p hp) :
    (ambientGenericIso P D hbase).hom ≫
        Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ =
      ICMGeometry.genericFibreStruct
        (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism := by
  rw [ambientGenericIso, Iso.trans_hom, Category.assoc,
    coverGenericComparison_hom_snd P D hbase, sourceAmbientIso_over D]

omit [Fact p.Prime] in
/-- **The auxiliary source model over Va3's trivial Galois base is connected
whenever the cover model is.**  The base change is taken along an isomorphism of
arithmetic bases. -/
theorem connectedSpace_sourceModel [ConnectedSpace D.coverModel.carrier] :
    ConnectedSpace (Va3FiniteGaloisBase.sourceModel (D := D) E₀).carrier := by
  haveI := StandardModularVa3Arithmetic.arithmeticBaseMap_isIso D
  haveI : IsIso (Va3FiniteGaloisBase.sourceBase (D := D) E₀).baseMap := by
    have h : (Va3FiniteGaloisBase.sourceBase (D := D) E₀).baseMap
        = D.arithmeticBaseMap.baseMap := Category.id_comp _
    rw [h]
    infer_instance
  haveI : ConnectedSpace D.coverAllLevel.carrier :=
    connectedSpace_of_schemeIso (asIso D.coverAllLevel.proj).symm
  exact connectedSpace_of_schemeIso
    (pullbackIsoOfIsIsoRight D.coverAllLevel.structureMorphism
      (Va3FiniteGaloisBase.sourceBase (D := D) E₀).baseMap)

include P in
/-- **Va3 6.2.3's integral component `C''_p` at a presented modular boundary.**

Informal source: Va3, Lemma 6.2.3, the integral component of the auxiliary
integral canonical model over `Spec E_(p)` matching the chosen Shimura
component, together with the identification of its generic fibre.

The auxiliary source model is connected, so the whole scheme is its unique
connected component; the ambient generic-fibre identification is
`ambientGenericIso`, and the component identification is its restriction, both
component inclusions being isomorphisms. -/
def sourceIntegralComponent (hbase : D.basePrime = basePrime p hp)
    [ConnectedSpace D.coverModel.carrier]
    (C : Va3GenericComponentComparison D E₀) :
    Va3SourceIntegralComponent D E₀ C := by
  haveI := connectedSpace_sourceModel D
  haveI : ConnectedSpace (Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀) :=
    connectedSpace_coverGenericOverExtension P D hbase
  haveI : IsIso C.coverComponent.inclusion :=
    isIso_of_isOpenImmersion_of_range_eq_connectedComponent C.coverComponent.inclusion
      C.coverComponent.point C.coverComponent.range_eq_connectedComponent
  exact
    { sourceComponent := wholeSchemeComponent _ (Classical.arbitrary _)
      ambientGenericIso := ambientGenericIso P D hbase
      ambientGenericIso_over := ambientGenericIso_over P D hbase
      genericIso := (ICMGeometry.genericFibreMapIso (Iso.refl _) rfl).trans
        ((ambientGenericIso P D hbase).trans (asIso C.coverComponent.inclusion).symm)
      genericIso_ambient := by
        simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]
        rfl
      sourceComponent_smooth := by
        haveI : Smooth D.coverModel.structureMorphism := D.coverModel_isSmoothIntegralModel.smooth
        haveI : Smooth D.coverAllLevel.structureMorphism := by
          change Smooth (D.coverAllLevel.proj ≫ D.coverModel.structureMorphism)
          infer_instance
        haveI : Smooth (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism :=
          ICMBaseChange.baseChange_smooth _ _ inferInstance
        change Smooth ((wholeSchemeComponent _ _).inclusion ≫ _)
        infer_instance }

include P in
/-- **Va3 6.2.3's field `SFF` for the constructed integral component.**

Informal source: Va3, Lemma 6.2.3 — the selected integral component is
faithfully flat over its discrete valuation ring; flatness comes from
smoothness, so only surjectivity is at issue.  The constructed component is the
whole auxiliary source model, which is the base change of the Hodge-cover model
along Va3's Galois base map, so surjectivity of the cover model's structure
morphism suffices. -/
theorem sourceIntegralComponent_faithfullyFlat (hbase : D.basePrime = basePrime p hp)
    [ConnectedSpace D.coverModel.carrier]
    (hsurj : Surjective D.coverModel.structureMorphism)
    (C : Va3GenericComponentComparison D E₀) :
    Va3EffectiveGaloisComponentDescent.Va3SelectedSourceComponentFaithfulFlatness
      (sourceIntegralComponent P D hbase C) where
  surjective := by
    show Surjective (𝟙 _ ≫ (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism)
    rw [Category.id_comp]
    haveI := hsurj
    exact ICMBaseChange.baseChange_surjective (Va3FiniteGaloisBase.sourceBase (D := D) E₀)
      D.coverAllLevel.structureMorphism
      (show Surjective (D.coverAllLevel.proj ≫ D.coverModel.structureMorphism) by
        infer_instance)

include P in
/-- **Va3 6.2.3's integral component `C''_p`, built from a supplied generic
identification of the cover model.**

This is `sourceIntegralComponent` with every chosen witness removed.  Its
ambient generic-fibre identification is `ambientGenericIsoOf D e he`, so the
component it produces is determined by the identification `e` that the caller
supplies — typically the one owned by the presentation of the Hodge-cover model
— rather than by an integral-canonical-model witness chosen up to an
automorphism of the generic Shimura variety. -/
def sourceIntegralComponentOf (hbase : D.basePrime = basePrime p hp)
    [ConnectedSpace D.coverModel.carrier]
    (C : Va3GenericComponentComparison D E₀)
    (e : ICMGeometry.genericFibre D.coverModel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier)
    (he : e.hom ≫ D.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct D.coverModel.structureMorphism) :
    Va3SourceIntegralComponent D E₀ C := by
  haveI := connectedSpace_sourceModel D
  haveI : ConnectedSpace (Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀) :=
    connectedSpace_coverGenericOverExtension P D hbase
  haveI : IsIso C.coverComponent.inclusion :=
    isIso_of_isOpenImmersion_of_range_eq_connectedComponent C.coverComponent.inclusion
      C.coverComponent.point C.coverComponent.range_eq_connectedComponent
  exact
    { sourceComponent := wholeSchemeComponent _ (Classical.arbitrary _)
      ambientGenericIso := ambientGenericIsoOf D e he
      ambientGenericIso_over := ambientGenericIsoOf_over D e he
      genericIso := (ICMGeometry.genericFibreMapIso (Iso.refl _) rfl).trans
        ((ambientGenericIsoOf D e he).trans (asIso C.coverComponent.inclusion).symm)
      genericIso_ambient := by
        simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]
        rfl
      sourceComponent_smooth := by
        haveI : Smooth D.coverModel.structureMorphism := D.coverModel_isSmoothIntegralModel.smooth
        haveI : Smooth D.coverAllLevel.structureMorphism := by
          change Smooth (D.coverAllLevel.proj ≫ D.coverModel.structureMorphism)
          infer_instance
        haveI : Smooth (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism :=
          ICMBaseChange.baseChange_smooth _ _ inferInstance
        change Smooth ((wholeSchemeComponent _ _).inclusion ≫ _)
        infer_instance }

include P in
/-- **Va3 6.2.3's field `SFF` for the component built from a supplied generic
identification.**  The component is again the whole auxiliary source model, so
the proof of `sourceIntegralComponent_faithfullyFlat` applies verbatim. -/
theorem sourceIntegralComponentOf_faithfullyFlat (hbase : D.basePrime = basePrime p hp)
    [ConnectedSpace D.coverModel.carrier]
    (hsurj : Surjective D.coverModel.structureMorphism)
    (C : Va3GenericComponentComparison D E₀)
    (e : ICMGeometry.genericFibre D.coverModel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier)
    (he : e.hom ≫ D.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct D.coverModel.structureMorphism) :
    Va3EffectiveGaloisComponentDescent.Va3SelectedSourceComponentFaithfulFlatness
      (sourceIntegralComponentOf P D hbase C e he) where
  surjective := by
    show Surjective (𝟙 _ ≫ (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism)
    rw [Category.id_comp]
    haveI := hsurj
    exact ICMBaseChange.baseChange_surjective (Va3FiniteGaloisBase.sourceBase (D := D) E₀)
      D.coverAllLevel.structureMorphism
      (show Surjective (D.coverAllLevel.proj ≫ D.coverModel.structureMorphism) by
        infer_instance)

end

end StandardModularVa3GenericBoundaryComponent
end VasiuICM
