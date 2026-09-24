import RequestProject.Vasiu.StandardModularVa3PrimeToPFullProduction
import RequestProject.Conditional.FullPrimeToPCanonicalModel

/-!
# The full prime-to-`p` object at the production boundary, and the finite-level separation

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): the full object `𝓜` is faithfully flat over
  `O` with a `G(𝔸_f^p)`-continuous action and an equivariant identification
  `𝓜_L ⥲ Sh_H(G,X)_L`.
* `Va3_src/Va3_2003.tex`, 3.2.3 2): the **quotients** `𝓜/H^p` below a compact
  open `H₀` are smooth of finite type over `O`, the transitions are finite
  étale, and `𝓜` is a pro-étale cover of `𝓜/H₀`.
* `Va3_src/Va3_2003.tex`, 3.2.3 3), 6): the EP, and "smooth integral model +
  EP = integral canonical model".
* `Va3_src/Va3_2003.tex`, proof of Lemma 6.2.3: the ambient `𝒞_p` is *regular
  formally smooth* with the EP; *smoothness and quasi-compactness of finite
  type* are asserted of `𝒞_p/ℋ₀`.

## What this module adds

`ModelGeometryBoundary.IsFullPrimeToPCanonicalModel` is the boundary-level form
of the source-faithful full-object predicate
`ICMGeometry.IsFullPrimeToPCanonicalModel`: the same generic identification that
`ModelGeometryBoundary.IsIntegralCanonicalModel` asks for, with Mathlib's
`Smooth` replaced by what the source actually asserts about the full object
(flat, surjective, quasi-compact, EP).

Its point is `ModularPrimeToPICM.isFullPrimeToPCanonicalModel`: over the
source-faithful carrier of `StandardModularHeckePrimeToPModel`, the **only**
remaining input is the source's own generic identification [Va3, 3.2.3 1)].
Compare:

* `ActualModularProductionInput.baseModel_isICM_full_of_smooth_of_genericIso`
  needs, in addition, Mathlib smoothness of `𝓜`;
* `ActualModularProductionInput.not_baseModel_isICM_full_of_action_nondiscrete`
  shows that this addition is *refutable* as soon as the prime-to-`p` action is
  non-discrete.

So the full-object predicate is the one that can hold, and the finite-type
predicate is the one that cannot — for the full object.

The module also records the **finite-level separation** (Part C of the repair):
at a compact open level below `H₀` the carrier does provide the source's
finite-type geometry (`ModularPrimeToPICM.finiteLevelGeometry`), and it
deliberately does *not* provide the extension property there — the negative
results of `StandardModularVa3PrimeToPLevelAudit` and
`StandardModularLevelThreeNoExtensionProperty` remain the permanent guards.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

open CategoryTheory AlgebraicGeometry

namespace ModelGeometryBoundary

universe v

/-- **`M` is a full prime-to-`p` canonical model of `(G,X,H,v)`** — the
boundary-level form of [Va3, 3.2.3 1), 3), 6)] *for the full object*.

The witness is the same actual generic-fibre isomorphism as in
`ModelGeometryBoundary.IsIntegralCanonicalModel`, but the geometric clauses are
the ones the source attaches to `𝓜` itself: faithful flatness, quasi-compactness
over the arithmetic base, and the extension property.  Mathlib's `Smooth` — i.e.
smoothness *of finite presentation* — is deliberately absent; by
[Va3, 3.2.3 2)] it belongs to the finite compact-open quotients `𝓜/H^p`. -/
def IsFullPrimeToPCanonicalModel {S : ShimuraDatumBoundary.{v}} (B : ModelGeometryBoundary.{v} S)
    (G : AffineGroupHopf.{0, v} ℚ) (H : FiniteAdelicLevel G) (X : S.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E)
    (M : IntegralModelScheme w.localRing) : Prop :=
  let V := B.genericShimuraVariety G H X E w
  ∃ e : ICMGeometry.genericFibre M.structureMorphism ≅ V.carrier,
    ICMGeometry.IsFullPrimeToPCanonicalModel V.testClass M.structureMorphism
      V.structureMorphism e

variable {S : ShimuraDatumBoundary.{v}} (B : ModelGeometryBoundary.{v} S)
  {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
  {E : ReflexNumberField} {w : ReflexPrimeDatum E} {M : IntegralModelScheme w.localRing}

/-- A full prime-to-`p` canonical model is actually flat over `Spec O_(v)`
([Va3, 3.2.3 1)]). -/
theorem icmFull_flat (h : B.IsFullPrimeToPCanonicalModel G H X E w M) :
    Flat M.structureMorphism := by
  obtain ⟨_, he⟩ := h
  exact he.flat

/-- A full prime-to-`p` canonical model is actually surjective onto
`Spec O_(v)` ([Va3, 3.2.3 1)]). -/
theorem icmFull_surjective (h : B.IsFullPrimeToPCanonicalModel G H X E w M) :
    Surjective M.structureMorphism := by
  obtain ⟨_, he⟩ := h
  exact he.surjective

/-- A full prime-to-`p` canonical model is actually quasi-compact over
`Spec O_(v)`; this is the clause [Va3, 6.2.3] uses of the ambient object. -/
theorem icmFull_quasiCompact (h : B.IsFullPrimeToPCanonicalModel G H X E w M) :
    QuasiCompact M.structureMorphism := by
  obtain ⟨_, he⟩ := h
  exact he.quasiCompact

/-- A full prime-to-`p` canonical model actually has Vasiu's extension property
for the healthy-regular test class attached to its generic Shimura variety
([Va3, 3.2.3 3)]). -/
theorem icmFull_extensionProperty (h : B.IsFullPrimeToPCanonicalModel G H X E w M) :
    ICMGeometry.HasExtensionProperty (B.genericShimuraVariety G H X E w).testClass
      M.structureMorphism := by
  obtain ⟨_, he⟩ := h
  exact he.extensionProperty

/-- **Compatibility bridge for the old finite-type interface** (Part G): an
ordinary integral canonical model in the sense of
`ModelGeometryBoundary.IsIntegralCanonicalModel`, quasi-compact over its base, is
a full prime-to-`p` canonical model.  Finite-type results therefore remain
usable through the new predicate. -/
theorem IsIntegralCanonicalModel.toFullPrimeToP
    (h : B.IsIntegralCanonicalModel G H X E w M) (hqc : QuasiCompact M.structureMorphism) :
    B.IsFullPrimeToPCanonicalModel G H X E w M := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.toFullPrimeToP hqc⟩

/-- **The exact gap**: a full prime-to-`p` canonical model is an integral
canonical model in the finite-type sense precisely when Mathlib smoothness is
supplied from outside.  For Va3's full object that supplement is refutable
(`ActualModularProductionInput.not_baseModel_isICM_full_of_action_nondiscrete`),
which is why the production must consume the full-object predicate. -/
theorem IsFullPrimeToPCanonicalModel.toIsIntegralCanonicalModel_of_smooth
    (h : B.IsFullPrimeToPCanonicalModel G H X E w M) (hsm : Smooth M.structureMorphism) :
    B.IsIntegralCanonicalModel G H X E w M := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.isIntegralCanonicalModel_of_smooth hsm⟩

end ModelGeometryBoundary

namespace StandardModularActualProduction

open ModularCurveLiteralSemantics FiniteLevel
open StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularActualCoverNormalization
open StandardModularHeckePrimeToPModel

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p}

omit [Fact p.Prime] in
/-- **The source-faithful base-model clause of the modular production, with no
smoothness of the full object.**

Informal source: [Va3, 3.2.3 1), 3), 6)] for `𝓜` at the exact adjoint generic
object of the production index.

The only hypothesis is the source's own generic identification
`𝓜_K ≅ Sh` over `Spec K` ([Va3, 3.2.3 1)]).  Faithful flatness is the carrier's
clauses `model_flat`, `model_surjective`; quasi-compactness is the theorem
`ModularPrimeToPICM.quasiCompact_model` (from the inverse system of finite
levels); the extension property is the theorem
`ModularPrimeToPICM.model_extensionProperty` (by pro-étale descent from the
level-wise extension clause).

Contrast `baseModel_isICM_full_of_smooth_of_genericIso`, which needs in addition
Mathlib's `Smooth (𝓜 ⟶ Spec O_(v))`, and
`not_baseModel_isICM_full_of_action_nondiscrete`, which refutes that addition
whenever the prime-to-`p` Hecke action is non-discrete. -/
theorem baseModel_isFullICM_of_genericIso (X : ModularPrimeToPICM p hp)
    (e : ICMGeometry.genericFibre X.model.structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
    (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct X.model.structureMorphism) :
    (actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsFullPrimeToPCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model := by
  letI := X.topGroup
  have hT : (adjointGenericObject p hp five_le_p).testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing) :=
    (actualModularBoundary
      (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety_testClass _ _ _ _ _
  refine ⟨e, ?_⟩
  refine
    { flat := X.model_flat
      surjective := X.model_surjective
      quasiCompact := X.quasiCompact_model
      genericIso_over := he
      extensionProperty := ?_ }
  rw [hT]
  exact X.model_extensionProperty

/-- **The full-object predicate is not refuted by non-discreteness of the Hecke
action**, whereas the finite-type predicate is.

The two theorems side by side are the whole content of the source-fidelity
separation: under the same hypotheses (a carrier plus the generic
identification), `baseModel_isFullICM_of_genericIso` holds unconditionally while
`not_baseModel_isICM_full_of_action_nondiscrete` refutes
`ModelGeometryBoundary.IsIntegralCanonicalModel` for the same object. -/
theorem baseModel_isFullICM_and_not_isICM_of_action_nondiscrete
    (X : ModularPrimeToPICM p hp)
    (e : ICMGeometry.genericFibre X.model.structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
    (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct X.model.structureMorphism)
    (hne : ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
      H.toSubgroup ≤ X.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (X.action h).toHom ≠ 𝟙 X.model.carrier) :
    (actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsFullPrimeToPCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model ∧
      ¬ (actualModularBoundary
          (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model :=
  ⟨baseModel_isFullICM_of_genericIso X e he,
    not_baseModel_isICM_full_of_action_nondiscrete X hne⟩

/-- The exact Hodge-cover generic Shimura object of the production index: the
object that the cover model's generic fibre has to be identified with in
[Va3, 3.2.3 1)] at the cover index ([Va3, 6.1.2]). -/
abbrev coverGenericObject (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp) :=
  (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
    ModularCurveShimura.rationalGroup
    (standardModularCoverPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p))
    (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)

omit [Fact p.Prime] in
/-- **Part E, cover side: the same separation applies to the Hodge cover.**

[Va3, 6.1.2] produces the Hodge-cover model `𝓜₁` as a *pro-étale cover* of `𝓜`,
hence again as a full prime-to-`p` object, not as a scheme of finite type.  So
whenever the cover model is presented by a full prime-to-`p` carrier whose Hecke
action is non-discrete, the production's clause `coverModel_isICM` — whose
`smooth` field is Mathlib's — is refuted exactly as on the base side.

This is the formal version of the Part E verdict that `coverModel_isICM`, in its
present finite-type form, is an artifact of the old interface rather than a
source theorem. -/
theorem not_coverModel_isICM_full_of_action_nondiscrete (Y : ModularPrimeToPICM p hp)
    (hne : ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
      H.toSubgroup ≤ Y.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (Y.action h).toHom ≠ 𝟙 Y.model.carrier) :
    ¬ (actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) Y.model := by
  letI := Y.topGroup
  rintro ⟨e, he⟩
  exact FullHeckeICM.FullPrimeToPICM.not_smooth_model Y.toFull hne he.smooth

omit [Fact p.Prime] in
/-- **Part E, cover side, positive form**: the source-faithful clause for the
Hodge-cover model.  As on the base side, the only input is the generic
identification of [Va3, 3.2.3 1)] at the cover index; faithful flatness,
quasi-compactness and the extension property are theorems of the carrier. -/
theorem coverModel_isFullICM_of_genericIso (Y : ModularPrimeToPICM p hp)
    (e : ICMGeometry.genericFibre Y.model.structureMorphism ≅
      (coverGenericObject p hp five_le_p).carrier)
    (he : e.hom ≫ (coverGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct Y.model.structureMorphism) :
    (actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsFullPrimeToPCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) Y.model := by
  letI := Y.topGroup
  have hT : (coverGenericObject p hp five_le_p).testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing) :=
    (actualModularBoundary
      (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety_testClass _ _ _ _ _
  refine ⟨e, ?_⟩
  refine
    { flat := Y.model_flat
      surjective := Y.model_surjective
      quasiCompact := Y.quasiCompact_model
      genericIso_over := he
      extensionProperty := ?_ }
  rw [hT]
  exact Y.model_extensionProperty

omit [Fact p.Prime] in
/-- **The production's present base-model clause, decomposed exactly.**

For Va3's full prime-to-`p` object the clause
`ModelGeometryBoundary.IsIntegralCanonicalModel` that the live production
demands is *equivalent* to the source-faithful full-object predicate together
with one extra Prop: Mathlib's `Smooth (𝓜 ⟶ Spec O_(v))`.

The forward direction uses `ModularPrimeToPICM.quasiCompact_model` (so no
quasi-compactness has to be assumed), the backward direction is
`IsFullPrimeToPCanonicalModel.toIsIntegralCanonicalModel_of_smooth`.

This pins the residual source-fidelity defect of the production signature to a
single Prop, which
`not_baseModel_isICM_full_of_action_nondiscrete` then refutes whenever the
prime-to-`p` Hecke action is non-discrete. -/
theorem baseModel_isICM_iff_isFullICM_and_smooth (X : ModularPrimeToPICM p hp) :
    (actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model ↔
      (actualModularBoundary
          (exactModularGenericPackage p hp five_le_p)).IsFullPrimeToPCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model ∧
        Smooth X.model.structureMorphism := by
  constructor
  · intro h
    exact ⟨ModelGeometryBoundary.IsIntegralCanonicalModel.toFullPrimeToP _ h
      X.quasiCompact_model, ModelGeometryBoundary.icm_smooth _ h⟩
  · rintro ⟨h, hsm⟩
    exact ModelGeometryBoundary.IsFullPrimeToPCanonicalModel.toIsIntegralCanonicalModel_of_smooth
      _ h hsm

/-- **Permanent semantic guard: the present production signature cannot accept
Va3's full object when the prime-to-`p` Hecke action is non-discrete.**

If some `ActualModularProductionInput` had Va3's full prime-to-`p` model as its
base model, its field `baseModel_isICM` would assert
`ModelGeometryBoundary.IsIntegralCanonicalModel` — hence Mathlib smoothness — of
the full object, which `not_baseModel_isICM_full_of_action_nondiscrete` refutes.

This is the precise statement of the architectural defect that the repair
addresses: the production input demands of the *full* pro-object a predicate
that only its *finite quotients* can satisfy.  It is a guard, not a production
assumption. -/
theorem not_exists_productionInput_baseModel_eq_of_action_nondiscrete
    (X : ModularPrimeToPICM p hp)
    (hne : ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
      H.toSubgroup ≤ X.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (X.action h).toHom ≠ 𝟙 X.model.carrier) :
    ¬ ∃ M : _root_.VasiuICM.StandardModularActualProduction.ActualModularProductionInput
        p hp five_le_p, M.baseModel = X.model := by
  rintro ⟨M, hM⟩
  refine not_baseModel_isICM_full_of_action_nondiscrete (five_le_p := five_le_p) X hne ?_
  exact hM ▸ M.baseModel_isICM

/-! ### The public endpoint with its one residual artifact named explicitly -/

/-- **The public Target-M endpoint over the full prime-to-`p` object, with the
source-faithful clause separated from the residual artifact.**

The ambient hypotheses are now displayed as two *separate* Props:

* `hfull` — the source-faithful full-object clause [Va3, 3.2.3 1), 3), 6)],
  which `baseModel_isFullICM_of_genericIso` supplies from the carrier plus the
  generic identification alone;
* `hsm` — Mathlib's `Smooth (𝓜 ⟶ Spec O_(v))`, the **only** remaining
  non-source-faithful assumption of the live production path, refuted by
  `not_baseModel_isICM_full_of_action_nondiscrete` as soon as the prime-to-`p`
  Hecke action is non-discrete.

By `baseModel_isICM_iff_isFullICM_and_smooth` the conjunction is exactly the
old conflated clause `baseModel_isICM`, so no conclusion is weakened and no
hypothesis is added: this is the same endpoint with the defect named.  The
remaining clauses are [Va3, 6.1.2] for the Hodge cover. -/
theorem targetMConclusion_ofFullObject (X : ModularPrimeToPICM p hp)
    (hfull : (actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsFullPrimeToPCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) X.model)
    (hsm : Smooth X.model.structureMorphism)
    (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p X.model
        (ModelGeometryBoundary.IsFullPrimeToPCanonicalModel.toIsIntegralCanonicalModel_of_smooth
          _ hfull hsm))
    (toBase_etale : Etale coverPresentation.toBase)
    (toBase_surjective : Surjective coverPresentation.toBase)
    (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
    (coverModel_connected : ConnectedSpace coverPresentation.model.carrier) :
    TargetMConclusion
      (honestM1WitnessCorrectedFull X
        (ModelGeometryBoundary.IsFullPrimeToPCanonicalModel.toIsIntegralCanonicalModel_of_smooth
          _ hfull hsm)
        coverPresentation toBase_etale toBase_surjective coverModel_isICM
        coverModel_connected).input.toSpineInput :=
  targetMConclusion_ofPrimeToPFull X _ coverPresentation toBase_etale toBase_surjective
    coverModel_isICM coverModel_connected

end ActualModularProductionInput

end StandardModularActualProduction

namespace StandardModularHeckePrimeToPModel

open FiniteLevel ModularCurveLiteralSemantics

namespace ModularPrimeToPICM

variable {p : ℕ} {hp : p.Prime} (X : ModularPrimeToPICM p hp)

/-- **Part C at the modular index: the finite compact-open levels carry the
source's finite-type geometry** ([Va3, 3.2.3 2)]).

Below the base level `H₀` the quotient `𝓜/H^p` is smooth, locally of finite
type, quasi-compact and surjective over `Spec O_(v)`.  None of this is asserted
of the full object `𝓜`, and conversely the extension property — which `𝓜` has as
a theorem — is *not* asserted here. -/
theorem finiteLevelGeometry {H : CompactOpenSubgroup (primeToPGroup p hp)}
    (h : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    Smooth (X.levels H).structMor ∧ LocallyOfFiniteType (X.levels H).structMor ∧
      QuasiCompact (X.levels H).structMor ∧ Surjective (X.levels H).structMor :=
  letI := X.topGroup
  FullHeckeICM.FullPrimeToPICM.finiteLevelGeometry X.toFull h

/-- **The finite levels are admissible healthy regular test schemes**
([Va3, 3.2.2 1)], [Pur, Prop. 4.1]: Faltings' theorem).  This is what a finite level may
be used *for*; it is not the statement that a finite level *has* the extension
property, which `StandardModularLevelThreeNoExtensionProperty` refutes at the
level-three level. -/
theorem level_isHealthyRegular {H : CompactOpenSubgroup (primeToPGroup p hp)}
    (h : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass
      ((basePrime p hp).localRing)).IsHealthyRegular (X.levels H).structMor :=
  letI := X.topGroup
  FullHeckeICM.FullPrimeToPICM.level_isHealthyRegular X.toFull h

end ModularPrimeToPICM

end StandardModularHeckePrimeToPModel

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.ModelGeometryBoundary.IsIntegralCanonicalModel.toFullPrimeToP
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isFullICM_of_genericIso
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isFullICM_and_not_isICM_of_action_nondiscrete
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.baseModel_isICM_iff_isFullICM_and_smooth
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.not_exists_productionInput_baseModel_eq_of_action_nondiscrete
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.coverModel_isFullICM_of_genericIso
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.not_coverModel_isICM_full_of_action_nondiscrete
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetMConclusion_ofFullObject
#print axioms
  VasiuICM.StandardModularHeckePrimeToPModel.ModularPrimeToPICM.finiteLevelGeometry
