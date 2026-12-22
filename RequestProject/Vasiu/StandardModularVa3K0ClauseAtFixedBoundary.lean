import RequestProject.Vasiu.StandardModularFixedGenericK0Components
import RequestProject.Vasiu.StandardModularVa3ModularComponentComparison

/-!
# Va3 6.2.3's `K₀` clause is a theorem at the fixed modular boundary

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.
* `Va3_src/Va3_2003.tex`, line 664: `K₀ = W(𝔽)[1/p]`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up`, component step.

`StandardModularFixedModelBoundary.modularVa3ComponentComparisonAtK0` produces
Va3's field `C` from two inputs: the matching component on the Hodge-cover side
with its comparison isomorphism, and the source's `K₀`-level clause `hK0` at the
exact index `Va3FiniteGaloisBase.coverGenericOverExtension` of the trivial
reflex-generated Galois base.  Its module docstring records that the second one
was proved in this repository only for the fine level-three base
(`StandardModularVa3ComparisonBase.geometrically_connectedSpace_component_baseChange_K0`),
and that transporting it to Va3's own index was *not* done.

This module does the transport, so `hK0` is no longer an input at the fixed
modular boundary.  The three ingredients are:

* the arithmetic generic base at the modular reflex prime is `Spec ℚ`
  (`StandardModularGenericBaseRational`), so every morphism `Spec K₀ ⟶` it, and
  every morphism between two such bases, is the canonical one
  (`hom_to_specRat_unique`, `isIso_of_iso_specRat`);
* the fixed boundary is level-blind, so the Hodge-cover generic Shimura variety
  of any transfer datum over it *is* the fine level-three modular scheme
  (`exists_iso_modularGeneric`);
* the scalar extension to the trivial Galois base and the base change along the
  finite Shimura map are therefore both harmless: the `K₀`-base change of the
  cover-side component is the `K₀`-base change of `Spec CoordinateRing`
  (`geometrically_connectedSpace_component_fixedGeneric_K0`).

Main results.

* `connectedSpace_coverGenericOverExtension` — at the fixed boundary the
  cover-side generic object over the trivial Galois base is connected, so Va3's
  chosen cover component is the whole scheme;
* `hK0_of_fixedBoundary` — **Va3 6.2.3's `K₀` clause at the fixed modular
  boundary**, for every transfer datum over it, every trivial-Galois-base cover
  component, and Va3's own comparison base `K₀ = Frac(W(𝔽̄_p))`;
* `modularVa3ComponentComparisonAtK0OfComparison` — the resulting producer of
  Va3's field `C`, whose only remaining input is the cover-side component with
  its comparison isomorphism.

As in `StandardModularVa3ModularComponentComparison`, the cover-side comparison
is deliberately *not* manufactured here from the level-blindness of the fixed
boundary.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace StandardModularVa3K0Clause

open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularLevelThreeGenericScheme StandardModularVa3ComparisonBase
open StandardModularFixedGenericK0Components

/-! ## Morphisms to `Spec ℚ` -/

/-- **A morphism from the spectrum of a characteristic-zero field to `Spec ℚ` is
unique**, because `ℚ` is initial among such rings.  At the modular indices this
makes every arithmetic base map between generic bases the canonical one. -/
theorem hom_to_specRat_unique {R : CommRingCat} (hsub : Subsingleton (ℚ →+* R))
    (a b : Spec R ⟶ Spec (CommRingCat.of ℚ)) : a = b := by
  rw [← Spec.map_preimage a, ← Spec.map_preimage b]
  congr 1
  exact CommRingCat.hom_ext (Subsingleton.elim _ _)

/-- **Any morphism between two schemes isomorphic to `Spec ℚ` is an
isomorphism.** -/
theorem isIso_of_iso_specRat {X Y : Scheme.{0}} (σx : X ≅ Spec (CommRingCat.of ℚ))
    (σy : Y ≅ Spec (CommRingCat.of ℚ)) (f : X ⟶ Y) : IsIso f := by
  have hmid : σx.inv ≫ f ≫ σy.hom = 𝟙 (Spec (CommRingCat.of ℚ)) :=
    hom_to_specRat_unique inferInstance _ _
  have hf : f = σx.hom ≫ σy.inv := by
    calc f = σx.hom ≫ (σx.inv ≫ f ≫ σy.hom) ≫ σy.inv := by simp
      _ = σx.hom ≫ σy.inv := by rw [hmid, Category.id_comp]
  rw [hf]
  infer_instance

/-- A base change along an isomorphism changes nothing. -/
def pullbackIsoOfIsIsoRight {X S T : Scheme.{0}} (f : X ⟶ S) (g : T ⟶ S) [IsIso g] :
    X ≅ pullback f g where
  hom := pullback.lift (𝟙 X) (f ≫ inv g) (by simp)
  inv := pullback.fst f g
  hom_inv_id := by simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp
    · have hc := pullback.condition (f := f) (g := g)
      simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
      rw [← Category.assoc, hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Connectedness transports along an isomorphism of schemes. -/
theorem connectedSpace_of_schemeIso {X Y : Scheme.{0}} (e : X ≅ Y) [ConnectedSpace X] :
    ConnectedSpace Y :=
  e.schemeIsoToHomeo.surjective.connectedSpace e.schemeIsoToHomeo.continuous

/-! ## The fixed boundary's generic objects are the fine level-three scheme -/

variable (p : ℕ) (hp : p.Prime) [Fact p.Prime]

omit [Fact p.Prime] in
/-- The fixed modular generic scheme over `Spec ℚ`: the structure morphism of the
fine level-three scheme, followed by the identification of `Spec ℚ` with Va3's
arithmetic generic base. -/
theorem fixedGenericStructureMorphism_comp_genericBaseRatIso :
    fixedGenericStructureMorphism p hp ≫ (genericBaseRatIso p hp).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ
        StandardModularFineLevelThreeScheme.CoordinateRing)) := by
  rw [fixedGenericStructureMorphism_eq, Category.assoc,
    ratToGenericBase_comp_genericBaseRatIso_hom, Category.comp_id]

omit [Fact p.Prime] in
/-- **Every generic Shimura variety of the fixed modular boundary at the modular
reflex prime is the fine level-three modular scheme over `Spec ℚ`.**

The statement is made at an arbitrary reflex prime equal to the modular one, so
that it applies at the base, cover and target primes of a transfer datum without
any transport of the dependent index. -/
theorem exists_iso_modularGeneric
    (v : ReflexPrimeDatum (boundary.reflexField (.adjoint))) (hv : v = basePrime p hp) :
    ∃ (ψ : (modularGenericShimuraVariety p hp (boundary.reflexField (.adjoint)) v).carrier ≅
        Spec (CommRingCat.of StandardModularFineLevelThreeScheme.CoordinateRing))
      (σ : ICMGeometry.genericBase v.localRing ≅ Spec (CommRingCat.of ℚ)),
      (modularGenericShimuraVariety p hp (boundary.reflexField (.adjoint)) v).structureMorphism ≫
          σ.hom =
        ψ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ
          StandardModularFineLevelThreeScheme.CoordinateRing)) := by
  subst hv
  rw [modularGenericShimuraVariety_base]
  refine ⟨Iso.refl _, genericBaseRatIso p hp, ?_⟩
  rw [Iso.refl_hom, Category.id_comp]
  exact fixedGenericStructureMorphism_comp_genericBaseRatIso p hp

/-! ## Va3's `K₀` clause at the fixed modular boundary -/

variable {p hp}
variable {Lb : GoodEmbeddingBoundary}
variable (D : CorrectedPreabelianTransferData p hp boundary Lb
  (modularModelGeometryBoundary p hp))
variable [IsDomain D.targetPrime.localRing]

/-- Abbreviation for the trivial reflex-generated Galois base at the target
reflex prime, i.e. Va3's `E_(p)` at the modular indices. -/
local notation "E₀" => trivialGaloisBase D.targetPrime.localRing

/-- The cover-side generic object of a transfer datum over the fixed boundary,
*before* the (trivial) scalar extension: the base change of the Hodge-cover
generic Shimura variety along the finite Shimura map's arithmetic base map. -/
abbrev coverGenericBaseChange : Scheme.{0} :=
  pullback D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
    D.targetToCoverFiniteMap.genericBaseMap

omit [Fact p.Prime] [IsDomain D.targetPrime.localRing] in
/-- **The arithmetic base map of the modular finite Shimura map is an
isomorphism**: both its source and its target are the arithmetic generic base at
the modular reflex prime, hence `Spec ℚ`. -/
theorem genericBaseMap_isIso (hbase : D.basePrime = basePrime p hp) :
    IsIso D.targetToCoverFiniteMap.genericBaseMap := by
  obtain ⟨-, σt, -⟩ := exists_iso_modularGeneric p hp D.targetPrime
    ((StandardModularVa3Arithmetic.targetPrime_eq D).trans hbase)
  obtain ⟨-, σc, -⟩ := exists_iso_modularGeneric p hp D.coverPrime hbase
  exact isIso_of_iso_specRat σt σc _

omit [Fact p.Prime] in
/-- **The cover-side generic object over the trivial Galois base is
connected.**  It is the fine level-three modular scheme, whose coordinate ring is
a domain, base changed along two isomorphisms. -/
theorem connectedSpace_coverGenericOverExtension (hbase : D.basePrime = basePrime p hp) :
    ConnectedSpace (Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀) := by
  haveI := genericBaseMap_isIso D hbase
  obtain ⟨ψ, σc, -⟩ := exists_iso_modularGeneric p hp D.coverPrime hbase
  haveI : ConnectedSpace
      (Spec (CommRingCat.of StandardModularFineLevelThreeScheme.CoordinateRing)) :=
    connectedSpace_Spec_of_isDomain _
  haveI hcov : ConnectedSpace D.coverGenericShimuraVarietyAtCoverPrime.carrier :=
    connectedSpace_of_schemeIso ψ.symm
  haveI h1 : ConnectedSpace (coverGenericBaseChange D) :=
    connectedSpace_of_schemeIso
      (pullbackIsoOfIsIsoRight D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
        D.targetToCoverFiniteMap.genericBaseMap)
  exact connectedSpace_of_schemeIso (selfPullbackIso (pullback.snd
    D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
    D.targetToCoverFiniteMap.genericBaseMap))

/-- **Va3 Lemma 6.2.3's `K₀` clause at the fixed modular boundary.**

For every transfer datum over the fixed modular boundary, every connected
component `coverComponent` of the cover-side generic object over the trivial
reflex-generated Galois base, and Va3's own comparison base
`K₀ = Frac(W(𝔽̄_p))`, every connected component of the `K₀`-base change of that
cover component is geometrically connected over `K₀`.

This is the literal clause of the source, at the exact index at which
`Va3GenericComponentComparison` consumes it. -/
theorem hK0_of_fixedBoundary (hbase : D.basePrime = basePrime p hp) (hp3 : p ≠ 3)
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
  haveI := genericBaseMap_isIso D hbase
  haveI hconn := connectedSpace_coverGenericOverExtension D hbase
  obtain ⟨ψ, σc, hfc⟩ := exists_iso_modularGeneric p hp D.coverPrime hbase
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
  have hΦsnd : Φ.hom ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ
          StandardModularFineLevelThreeScheme.CoordinateRing)))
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
      (Z.inclusion ≫ Φ.hom) ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ
          StandardModularFineLevelThreeScheme.CoordinateRing)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p)))) := by
    rw [Category.assoc, hΦsnd]
  rw [hrewrite]
  exact geometrically_connectedSpace_component_baseChange_K0 hp3 (Z.inclusion ≫ Φ.hom) Z.point
    (range_eq_connectedComponent_comp_iso Z.inclusion Φ Z.point
      Z.range_eq_connectedComponent)

/-! ## Va3's field `C` at the fixed modular boundary, with `hK0` discharged -/

open StandardModularFixedModelBoundary in
/-- **Va3 Lemma 6.2.3's field `C` at the fixed modular boundary, with the
source's `K₀` clause proved rather than assumed.**

Compared with
`StandardModularFixedModelBoundary.modularVa3ComponentComparisonAtK0`, the
geometric-connectedness clause `hK0` is no longer an input: it is the theorem
`hK0_of_fixedBoundary`.  The chosen component over the target reflex field is
the canonical whole-scheme component of the connected fixed modular generic
scheme, and the comparison base is Va3's own `K₀ = Frac(W(𝔽̄_p))`.

The single remaining input is exactly Va3's own Shimura-theoretic content: the
matching connected component on the Hodge-cover side together with the
isomorphism induced by the finite Shimura morphism.  As explained in
`StandardModularVa3ModularComponentComparison`, that input is deliberately not
manufactured from the level-blindness of the fixed boundary. -/
def modularVa3ComponentComparisonAtK0OfCoverComparison
    (hbase : D.basePrime = basePrime p hp) (hp3 : p ≠ 3)
    (coverComponent : SchemeConnectedComponent
      (Va3FiniteGaloisBase.coverGenericOverExtension (D := D)
        (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D)))
    (comparison : SchemeConnectedComponentIsoAlong
      (Va3FiniteGaloisBase.genericComparisonOverExtension (D := D)
        (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D))
      (trivialGaloisTargetComponent (modularTargetCanonicalComponent D)) coverComponent) :
    Va3GenericComponentComparison D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) :=
  modularVa3ComponentComparisonAtK0 D hbase coverComponent comparison
    (hK0_of_fixedBoundary D hbase hp3 coverComponent)

end StandardModularVa3K0Clause
end VasiuICM
