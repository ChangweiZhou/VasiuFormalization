import RequestProject.Conditional.CorrectedPreabelianTransferSourceData
import RequestProject.Conditional.AllLevelCoverWithEP

/-!
# Finite levels of an integral canonical model: extension property on the all-level object

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1), 6) (l. 1593): an integral canonical model is the
  **all-level** object `𝓜`, faithfully flat with the extension property.
* `Va3_src/Va3_2003.tex`, 3.2.3 2): the finite quotients `𝓜/H` below a base level are
  smooth of finite type, and `𝓜` is a pro-étale cover of them.
* `Va3_src/Va3_2003.tex`, 3.2.3.2 a) (l. 1663): a finite quotient has an extension
  property only over extensible pairs, not the extension property of 3.2.3 3).
* `GST_src/ST.tex`, 8.2.3–8.2.4 (l. 2887, l. 2893) and Va3 6.2.3 (l. 4705) keep the
  extension property on all-level objects.

## Why this module exists

`ICMGeometry.IsIntegralCanonicalModel` puts Mathlib `Smooth` (locally of finite presentation;
it does **not** force finite type, which also needs quasi-compactness — see
`docs/ITERATION_02_LOG.md`, track 0) and the extension property on **one** object.
At a finite level that is false for real Shimura data:
`StandardModularLevelThreeNoExtensionProperty` refutes the extension property of a
finite level of a non-compact modular curve, and the same multiplicative reduction
witness works at every finite level.  So every statement asserting
`ModelGeometryBoundary.IsIntegralCanonicalModel` of a finite-level model — the M1 target
`TargetMConclusion`, the transfer conclusion of `Va3Lemma623TransferTheorem`, the base
and cover fields of `CorrectedPreabelianTransferData` — is unsatisfiable by the real
objects (audit items 1, 2a, 2b of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`).

The predicate is split the way the source does
(`RequestProject.Conditional.AllLevelCoverWithEP` for the scheme-level halves):

* `ICMGeometry.IsSmoothIntegralModel` — the finite-level geometry of [Va3, 3.2.3 2)]:
  smooth, surjective, with a generic identification over `K`.  **No extension property.**
* `ICMGeometry.AllLevelCoverWithEP` — an all-level object `𝓜` over the finite model with
  a pro-étale cover `𝓜 → M` ([Va3, 3.2.3 2)]) and the extension property on `𝓜`
  ([Va3, 3.2.3 3)]).  Faithful flatness of `𝓜` ([Va3, 3.2.3 1)]) is derived, not assumed.
* `ModelGeometryBoundary.IsFiniteLevelModel` and `ModelGeometryBoundary.IsFiniteLevelOfICM`
  — the boundary-indexed forms.

It then restates the GST 8.2.4 transfer theorem with the corrected conclusion
(`Va3Lemma623SourceFaithfulTransferTheorem`, `gst_8_2_4_preabelian_transfer_sourceFaithful`).

## Relation to the old predicate

The old predicate implies the new one (`IsIntegralCanonicalModel.toIsFiniteLevelOfICM`:
take `𝓜 = M` and the identity cover), so nothing previously proved is lost.  The converse
fails for real data, which is the point: the new conclusion is the one real Shimura data
can satisfy.

## What is not done here

* The **inputs** of `CorrectedPreabelianTransferData` (`baseModel_isICM`,
  `coverModel_isICM`) still use the old finite-level predicate.  Inside the transfer file
  they supply only the generic identification, smoothness and surjectivity, except for
  `baseModel_extensionProperty` / `coverModel_extensionProperty`, whose consumers are the
  Va3 6.2.3 component step in `Va3ComponentNormalization`.  Retyping those inputs means
  reproving that step with the extension property on the all-level objects.
* `AllLevelCoverWithEP` records no generic identification of `𝓜` with the all-level
  Shimura variety: the boundary's generic Shimura variety is indexed by a single level,
  and the actual modular boundary is level-blind (audit item 7).
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory

/-! ## 1. The boundary-indexed predicates -/

namespace ModelGeometryBoundary

variable {S : ShimuraDatumBoundary.{v}} (B : ModelGeometryBoundary.{v} S)

/-- **`M` is a finite-level model of `(G,X,H,v)`** — [Va3, 3.2.3 2)] at the level `H`:
smooth and surjective over `Spec O_(v)`, with an actual generic identification with the
boundary's generic Shimura variety.  No extension property. -/
def IsFiniteLevelModel (G : AffineGroupHopf.{0, v} ℚ) (H : FiniteAdelicLevel G) (X : S.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) (M : IntegralModelScheme w.localRing) :
    Prop :=
  let V := B.genericShimuraVariety G H X E w
  ∃ e : ICMGeometry.genericFibre M.structureMorphism ≅ V.carrier,
    ICMGeometry.IsSmoothIntegralModel M.structureMorphism V.structureMorphism e

/-- **`M` is the finite level `H` of an integral canonical model of `(G,X,v)`** —
[Va3, 3.2.3 1), 2), 3)] with the extension property placed where the source places it:
`M` is a finite-level model, and an all-level object with the extension property (for the
boundary's test class) is a pro-étale cover of `M`. -/
def IsFiniteLevelOfICM (G : AffineGroupHopf.{0, v} ℚ) (H : FiniteAdelicLevel G) (X : S.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) (M : IntegralModelScheme w.localRing) :
    Prop :=
  B.IsFiniteLevelModel G H X E w M ∧
    ICMGeometry.HasAllLevelCoverWithEP (B.genericShimuraVariety G H X E w).testClass
      M.structureMorphism

variable {B} {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
  {E : ReflexNumberField} {w : ReflexPrimeDatum E} {M : IntegralModelScheme w.localRing}

/-- The old single-object predicate gives the finite-level geometry. -/
theorem IsIntegralCanonicalModel.toIsFiniteLevelModel
    (h : B.IsIntegralCanonicalModel G H X E w M) : B.IsFiniteLevelModel G H X E w M := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.toIsSmoothIntegralModel⟩

/-- **The old single-object predicate implies the new one**, along the identity cover.
Everything proved against `IsIntegralCanonicalModel` therefore also proves the corrected
statement; the corrected statement is strictly weaker and is the one real data can
satisfy. -/
theorem IsIntegralCanonicalModel.toIsFiniteLevelOfICM
    (h : B.IsIntegralCanonicalModel G H X E w M) : B.IsFiniteLevelOfICM G H X E w M :=
  ⟨IsIntegralCanonicalModel.toIsFiniteLevelModel h,
    ⟨ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty (B.icm_extensionProperty h)⟩⟩

/-- A finite-level model is smooth over `Spec O_(v)`. -/
theorem IsFiniteLevelModel.smooth (h : B.IsFiniteLevelModel G H X E w M) :
    Smooth M.structureMorphism := by
  obtain ⟨_, he⟩ := h
  exact he.smooth

/-- A finite-level model is surjective onto `Spec O_(v)`. -/
theorem IsFiniteLevelModel.surjective (h : B.IsFiniteLevelModel G H X E w M) :
    Surjective M.structureMorphism := by
  obtain ⟨_, he⟩ := h
  exact he.surjective

/-- The finite level of an integral canonical model is smooth over `Spec O_(v)`. -/
theorem IsFiniteLevelOfICM.smooth (h : B.IsFiniteLevelOfICM G H X E w M) :
    Smooth M.structureMorphism :=
  h.1.smooth

/-- A finite-level model with the extension property is an integral canonical model in
the old single-object sense. -/
theorem IsFiniteLevelModel.toIsIntegralCanonicalModel (h : B.IsFiniteLevelModel G H X E w M)
    (hep : ICMGeometry.HasExtensionProperty (B.genericShimuraVariety G H X E w).testClass
      M.structureMorphism) :
    B.IsIntegralCanonicalModel G H X E w M := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.toIsIntegralCanonicalModel hep⟩

end ModelGeometryBoundary

/-! ## 2. The GST 8.2.4 transfer theorem with the corrected conclusion -/

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

/-- **[Va3, Lem. 6.2.3] / [Va6, Prop. 2.4.3], the transfer theorem, with the conclusion
the source actually asserts.**

Same hypotheses as `Va3Lemma623TransferTheorem`.  The conclusion replaces "the target
normalization is an integral canonical model" (single-object: smooth *and* EP at the
finite level `H_{2p}`) by "the target normalization is the finite level `H_{2p}` of an
integral canonical model": smooth with a generic identification, and a pro-étale
all-level object over it carrying the extension property. -/
structure Va3Lemma623SourceFaithfulTransferTheorem {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  /-- The implication itself. -/
  apply_theorem :
    ProEtale.IsVasiuProEtaleCover D.coverNormalization →
    S.reflexField D.hodgeCover.coverDatum = S.reflexField D.hodgeCover.adjointDatum →
    (S.reflexField D.hodgeCover.adjointDatum).field ≤ (S.reflexField D.targetDatum).field →
    D.coverDerivedIdentification.IsIsomorphism →
    AffineGroupHopf.Hom.IsCentralIsogeny D.derivedIsogeny →
    ∃ (U : Scheme.{0})
      (i : U ⟶ D.baseModelOverTargetPrime.carrier)
      (n : (D.targetNormalizationModel
        (D.targetGenericToBaseChange D.targetGenericFunctoriality)).carrier ⟶ U),
      IsOpenImmersion i ∧ ProEtale.IsVasiuProEtaleCover n ∧
        n ≫ i = D.targetNormalizationMorphism
          (D.targetGenericToBaseChange D.targetGenericFunctoriality) ∧
        B.IsFiniteLevelOfICM D.targetGroup
          D.targetFiniteAdelicLevel D.targetDatum
          (S.reflexField D.targetDatum) D.targetPrime
          (D.targetNormalizationModel
            (D.targetGenericToBaseChange D.targetGenericFunctoriality))

/-- The old transfer theorem gives the corrected one. -/
def Va3Lemma623TransferTheorem.toSourceFaithful {B : ModelGeometryBoundary.{v} S}
    {D : CorrectedPreabelianTransferData p hp S Lb B} (Tr : Va3Lemma623TransferTheorem D) :
    Va3Lemma623SourceFaithfulTransferTheorem D where
  apply_theorem := fun h₁ h₂ h₃ h₄ h₅ => by
    obtain ⟨U, i, n, hopen, hpro, hfactor, hicm⟩ := Tr.apply_theorem h₁ h₂ h₃ h₄ h₅
    exact ⟨U, i, n, hopen, hpro, hfactor,
      ModelGeometryBoundary.IsIntegralCanonicalModel.toIsFiniteLevelOfICM hicm⟩

/-- **GST §8.2.4 with the corrected conclusion.**

As `gst_8_2_4_preabelian_transfer`, except that `M₂` is asserted to be the finite level
`H_{2p}` of an integral canonical model — smooth, generically identified, with a pro-étale
all-level object over it carrying the extension property — rather than to have the
extension property itself. -/
theorem gst_8_2_4_preabelian_transfer_sourceFaithful {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (Tr : Va3Lemma623SourceFaithfulTransferTheorem D) :
    (S.reflexField D.hodgeCover.coverDatum).field ≤ (S.reflexField D.targetDatum).field ∧
      ∃ (M₂ : IntegralModelScheme D.targetPrime.localRing) (U : Scheme.{0})
        (i : U ⟶ D.baseModelOverTargetPrime.carrier) (n : M₂.carrier ⟶ U)
        (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
          D.baseModelOverTargetPrime.carrier),
        IsOpenImmersion i ∧ IsClosedImmersion i ∧
          ProEtale.IsVasiuProEtaleCover n ∧
          SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i) ∧
          B.IsFiniteLevelOfICM D.targetGroup
            D.targetFiniteAdelicLevel D.targetDatum
            (S.reflexField D.targetDatum) D.targetPrime M₂ := by
  refine ⟨D.coverReflexField_le_target, ?_⟩
  let g := D.targetGenericToBaseChange D.targetGenericFunctoriality
  obtain ⟨U, i, n, hopen, hpro, hfactor, hfin⟩ :=
    Tr.apply_theorem D.coverModel_proEtale D.coverReflexField_eq D.baseReflexField_le
      D.coverDerivedIdentification_isIso D.derivedIsogeny_isCentralIsogeny
  have hcompIntegral : IsIntegralHom (n ≫ i) := by
    rw [hfactor]
    exact D.targetNormalizationMorphism_integral g
  have hclosed : IsClosedImmersion i :=
    isClosedImmersion_of_isOpenImmersion_of_surjective_of_comp_isIntegral
      n i hopen hpro.surjective hcompIntegral
  refine ⟨D.targetNormalizationModel g, U, i, n, g, hopen, hclosed, hpro, ?_, hfin⟩
  rw [hfactor]
  exact D.targetNormalization_isNormalization g

end VasiuICM
