import RequestProject.Conditional.CorrectedPreabelianTransferBase
import RequestProject.Concrete.AffineGroupMorphismProperties
import RequestProject.Foundations.ClosedImmersionFiniteUnramifiedInjective
import RequestProject.Va3.DerivedCentralIsogeny

/-!
# Va3 Remark 3.2.14, stated for the model boundary (open item of roadmap step 5)

Source: Va3 (`Va2.tex` l. 2003–2010): "Let `f : Sh(G,X) ↪ Sh(G₁,X₁)` be an injective map … Then for
any compact open subgroup `H^p` of `G(𝔸_f^p)`, the natural morphism
`Sh_{H^p × H}(G,X) → Sh_{H^p × H₁}(G₁,X₁) ×_{E(G₁,X₁)} E(G,X)` is a closed embedding. The proof
… is entirely similar to the proof of [De1, 1.15] … In particular `Sh_H(G,X)` is a closed subscheme
of `Sh_{H₁}(G₁,X₁) ×_{E(G₁,X₁)} E(G,X)`."

As in [De1, 1.15], the level on the target is a compact open subgroup containing the image of the
source level and small enough; this is stated as an existence. The morphism is the base change map
that the boundary attaches to a finite map of quadruples (`finiteMapFunctoriality`).

`Remark3214Statement B` is a **proposition about the boundary**, not proved here. It does not
follow from the boundary's fields: `finiteMapFunctoriality` supplies an integral morphism and
nothing more. What is missing is Deligne's [De1, 1.15], whose proof uses the adelic double-coset
description of the complex points and the finiteness of the relevant arithmetic groups.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory

universe v

variable {S : ShimuraDatumBoundary.{v}}

/-- Extract the decoupled algebraic-group `DerivedCentralIsogenyData` carried by a finite map of
Shimura quadruples. -/
def FiniteShimuraQuadrupleMap.derivedCentralIsogenyData
    {G₁ G₂ : AffineGroupHopf.{0, v} ℚ}
    {X₁ X₂ : S.Datum} {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) :
    DerivedCentralIsogenyData G₁ G₂ f.tripleMap.pairMap.hom where
  sourceDerived := f.tripleMap.sourceDerived
  targetDerived := f.tripleMap.targetDerived
  derivedMap := f.tripleMap.derivedMap
  derivedMap_commutes := f.tripleMap.derivedMap_commutes
  derivedMap_isCentralIsogeny := f.tripleMap.derivedMap_isCentralIsogeny

/-- Replace the target level of a finite map of quadruples by a smaller one that still contains
the image of the source level. -/
def FiniteShimuraQuadrupleMap.withTargetLevel {G₁ G₂ : AffineGroupHopf.{0, v} ℚ}
    {X₁ X₂ : S.Datum} {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) (H₂' : FiniteAdelicLevel G₂)
    (h : H₁.MapsTo H₂' f.tripleMap.pairMap.hom) :
    FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂' v₁ v₂ where
  tripleMap :=
    { sourceIsShimuraPair := f.tripleMap.sourceIsShimuraPair
      targetIsShimuraPair := f.tripleMap.targetIsShimuraPair
      pairMap := f.tripleMap.pairMap
      sourceDerived := f.tripleMap.sourceDerived
      targetDerived := f.tripleMap.targetDerived
      derivedMap := f.tripleMap.derivedMap
      derivedMap_commutes := f.tripleMap.derivedMap_commutes
      derivedMap_isCentralIsogeny := f.tripleMap.derivedMap_isCentralIsogeny
      levelCompatibility := h }
  targetReflexField_le_source := f.targetReflexField_le_source
  sourcePrime_liesOver_target := f.sourcePrime_liesOver_target

/-- Replacing the target level leaves the decoupled derived-group central isogeny datum unchanged. -/
@[simp]
theorem FiniteShimuraQuadrupleMap.withTargetLevel_derivedCentralIsogenyData
    {G₁ G₂ : AffineGroupHopf.{0, v} ℚ}
    {X₁ X₂ : S.Datum} {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) (H₂' : FiniteAdelicLevel G₂)
    (h : H₁.MapsTo H₂' f.tripleMap.pairMap.hom) :
    FiniteShimuraQuadrupleMap.derivedCentralIsogenyData
        (FiniteShimuraQuadrupleMap.withTargetLevel f H₂' h) =
      FiniteShimuraQuadrupleMap.derivedCentralIsogenyData f :=
  rfl

/-- **[Va3, Remark 3.2.14] / [De1, 1.15], for the boundary `B`.** For a finite map of quadruples
whose group map is a closed immersion (an injective map of Shimura pairs) and a compact open
source level, the target level can be shrunk, still containing the image of the source level, so
that the boundary's morphism `Sh_{H}(G,X) → Sh_{H₁}(G₁,X₁) ×_{E₁} E` is a closed immersion. -/
def Remark3214Statement (B : ModelGeometryBoundary S) : Prop :=
  ∀ {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂),
    f.tripleMap.pairMap.hom.IsClosedImmersion → H₁.IsCompactOpen → H₂.IsCompactOpen →
    ∃ (H₂' : FiniteAdelicLevel G₂) (hH₂' : H₁.MapsTo H₂' f.tripleMap.pairMap.hom),
      H₂'.IsCompactOpen ∧ H₂'.subgroup ≤ H₂.subgroup ∧
      IsClosedImmersion (B.finiteMapFunctoriality (FiniteShimuraQuadrupleMap.withTargetLevel f H₂' hH₂')).hom


/-! ## Va3 3.2.14 from the three steps of [De1, 1.15]

Deligne's proof of [De1, 1.15] (outline read; the text was not available here) has three steps:
for small target levels the comparison morphism is (1) finite and unramified, and (2)–(3) injective
on points (the stabilisation argument and the group-theoretic assertion, which uses Chevalley's
congruence theorem, [De1, 1.15.2]). `remark3214_of_deligneSteps` derives Va3 3.2.14 for the
boundary from these three properties, each a separate hypothesis: finiteness (Va3 §2.4
pro-finiteness), unramifiedness, and injectivity on `K`-points for every field `K`. The last is the
scheme-theoretic meaning of "injective"; with it the morphism is universally injective
([Stacks 01S4]), and a finite, unramified, universally injective morphism is a closed immersion. -/

section DeligneSteps

open AlgebraicGeometry

variable (B : ModelGeometryBoundary S)

/-- The comparison morphism of Va3 3.2.14 at a target level `H₂'`. -/
abbrev remark3214Hom {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) (H₂' : FiniteAdelicLevel G₂)
    (hH₂' : H₁.MapsTo H₂' f.tripleMap.pairMap.hom) :=
  (B.finiteMapFunctoriality (FiniteShimuraQuadrupleMap.withTargetLevel f H₂' hH₂')).hom

/-- **Va3 3.2.14 from the steps of [De1, 1.15].** If for every injective finite map of quadruples
and compact open levels some smaller target level containing the image of the source level makes
the comparison morphism finite, unramified and injective on `K`-points for every field `K`, then
`Remark3214Statement B` holds. -/
theorem remark3214_of_deligneSteps
    (hsteps : ∀ {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
      {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
      {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
      (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂),
      f.tripleMap.pairMap.hom.IsClosedImmersion → H₁.IsCompactOpen → H₂.IsCompactOpen →
      ∃ (H₂' : FiniteAdelicLevel G₂) (hH₂' : H₁.MapsTo H₂' f.tripleMap.pairMap.hom),
        H₂'.IsCompactOpen ∧ H₂'.subgroup ≤ H₂.subgroup ∧
        IsFinite (remark3214Hom B f H₂' hH₂') ∧
        FormallyUnramified (remark3214Hom B f H₂' hH₂') ∧
        ∀ (K : Type) [Field K], Function.Injective
          (fun g : Spec (CommRingCat.of K) ⟶ _ ↦ g ≫ remark3214Hom B f H₂' hH₂')) :
    Remark3214Statement B := by
  intro G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂ f hf h₁ h₂
  obtain ⟨H₂', hH₂', hc, hle, hfin, hunr, hinj⟩ := hsteps f hf h₁ h₂
  refine ⟨H₂', hH₂', hc, hle, ?_⟩
  have hui : UniversallyInjective (remark3214Hom B f H₂' hH₂') :=
    ((tfae_universallyInjective (remark3214Hom B f H₂' hH₂')).out 1 2).mpr hinj
  exact isClosedImmersion_of_isFinite_of_formallyUnramified_of_universallyInjective _

end DeligneSteps

end VasiuICM.Va3
