import RequestProject.Vasiu.StandardModularVa3PrimeToPResidualClause
import RequestProject.Vasiu.StandardModularVa3FullObjectPredicate
import RequestProject.Conditional.FullAmbientModelPair

/-!
# The production's ambient **pair** `(𝓜 , 𝓜/H₀)` at the modular index

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): the full object `𝓜` is faithfully flat over
  `O_(v)`, carries a continuous `G(𝔸_f^p)`-action, and is generically identified
  with the Shimura variety.
* `Va3_src/Va3_2003.tex`, 3.2.3 2): the **quotients** `𝓜/H^p` below a compact
  open `H₀` are **smooth of finite type** over `O_(v)`, the transitions are
  finite étale, and `𝓜` is a pro-étale cover of `𝓜/H₀`.
* `Va3_src/Va3_2003.tex`, 3.2.3 3), 6): the extension property, and "smooth
  integral model + EP = integral canonical model".
* `Va3_src/Va3_2003.tex`, proof of Lemma 6.2.3: `𝒞_p` is *regular formally
  smooth* with the EP and a continuous `ℋ`-action, while **smoothness and
  quasi-compactness of finite type** are asserted of `𝒞_p/ℋ₀`.

## What this module does

Until now the modular production had a single overloaded ambient object
`baseModel`, and two incompatible ways of filling it:

* `ofPrimeToPFull` put Va3's **full** object there, and had to assume Mathlib's
  `Smooth 𝓜` — refuted by
  `ActualModularProductionInput.not_baseModel_isICM_full_of_action_nondiscrete`
  as soon as the prime-to-`p` action is non-discrete;
* `ofPrimeToP` put a **finite compact-open quotient** `𝓜/H^p_fine` there, for
  which smoothness, local finite type, quasi-compactness and surjectivity are
  theorems of [Va3, 3.2.3 2)], and had to assume that finite level's own
  extension property.

`ModularAmbientPair` carries **both objects at once**, with the actual quotient
projection as the bridge:

| member | what it is | which properties it carries |
| --- | --- | --- |
| `fullModel` | `𝓜` | flat, surjective, quasi-compact, generic identification, **EP**, prime-to-`p` action, projective limit of the levels, pro-étale over the base level |
| `finiteModel` | `𝓜/H^p_fine` | **`Smooth`**, `LocallyOfFiniteType`, `QuasiCompact`, `Surjective`, finite-étale transitions, admissible healthy regular test scheme |
| `projection` | `𝓜 ⟶ 𝓜/H^p_fine` | the actual quotient projection with its universal property |

Every one of those properties is **derived** from the carrier; the pair assumes
nothing beyond the carrier and the source's own generic identification
[Va3, 3.2.3 1)] for the full object.

The live production is then run through the **finite** member
(`ofAmbientPair`), so that every Mathlib-smooth / finite-type consumer — the
strict-henselization component geometry and Va3 6.2.3's smoothness clause for
the compact quotient — is fed the finite-type object the source intends, while
the full object stays available, with its extension property and its full
prime-to-`p` action, as `full_isFullPrimeToPCanonicalModel`.

**No `Smooth 𝓜` anywhere.**  The public endpoint `targetMConclusion_ofAmbientPair`
has no smoothness hypothesis on the full prime-to-`p` object; the audit
`baseModel_isICM_iff_isFullICM_and_smooth` remains only as the regression
recording why the old single-object interface was too strong.

The one clause that remains an argument is the **extension property of the
finite member** at the smooth test class ([Va3, 3.2.3 3)] read at a finite level
and restricted to smooth test schemes; the source puts the extension property
on the full object only, so this is not a source clause — see audit item 2a of
`docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`).  It is not
supplied here and it is not claimed: `StandardModularVa3PrimeToPLevelAudit`
keeps it refutable at the level-three level, so it is a statement about a
strictly finer prime-to-`p` level, and the round report records the exact
theorem that would remove it.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularActualCoverNormalization
open StandardModularHeckePrimeToPModel
open ActualModularProductionInput

/-- **The ambient pair of the modular production**: Va3's full prime-to-`p`
object `𝓜` together with its compact-open quotient `𝓜/H^p_fine`.

The only field beyond the source-faithful carrier is the source's own generic
identification of [Va3, 3.2.3 1)] for the **full** object; the finite member,
the projection and all of their properties are derived. -/
structure ModularAmbientPair (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) where
  /-- The source-faithful prime-to-`p` Hecke carrier: the full object `𝓜` with
  its action, its compact-open tower, its base level `H₀` and its production
  level `H^p_fine ⊆ H₀`. -/
  carrier : ModularPrimeToPICM p hp
  /-- [Va3, 3.2.3 1)]: the generic identification of the **full** object with
  the exact adjoint generic Shimura object of the production index. -/
  fullGenericIso : ICMGeometry.genericFibre carrier.model.structureMorphism ≅
    (adjointGenericObject p hp five_le_p).carrier
  /-- [Va3, 3.2.3 1)]: that identification is an isomorphism of `K`-schemes. -/
  fullGenericIso_over :
    fullGenericIso.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct carrier.model.structureMorphism

namespace ModularAmbientPair

variable {p : ℕ} {hp : p.Prime} {five_le_p : 5 ≤ p} (P : ModularAmbientPair p hp five_le_p)

/-! ## The full member `𝓜` -/

/-- The full prime-to-`p` object `𝓜` of [Va3, 3.2.3 1)]. -/
abbrev fullModel : IntegralModelScheme (basePrime p hp).localRing := P.carrier.model

/-- [Va3, 3.2.3 1)]: the prime-to-`p` Hecke action lives on the **full**
member. -/
abbrev fullAction : HeckeAction (primeToPGroup p hp) P.fullModel.structureMorphism :=
  P.carrier.action

/-- **The full member satisfies the source-faithful full-object predicate**
([Va3, 3.2.3 1), 3), 6)]) at the exact adjoint generic object of the production
index: faithfully flat, quasi-compact over `Spec O_(v)`, generically identified
with the Shimura variety, and with the extension property.

Mathlib's `Smooth` is deliberately absent, and this theorem needs no smoothness
input: the only hypothesis is the pair's own generic identification. -/
theorem full_isFullPrimeToPCanonicalModel [Fact p.Prime] :
    (actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsFullPrimeToPCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) P.fullModel :=
  baseModel_isFullICM_of_genericIso P.carrier P.fullGenericIso P.fullGenericIso_over

/-- [Va3, 3.2.3 1)]: the full member is flat over `Spec O_(v)`. -/
theorem full_flat : Flat P.fullModel.structureMorphism := P.carrier.model_flat

/-- [Va3, 3.2.3 1)]: the full member is surjective onto `Spec O_(v)`. -/
theorem full_surjective : Surjective P.fullModel.structureMorphism :=
  P.carrier.model_surjective

/-- [Va3, 6.2.3]: the full member is quasi-compact over `Spec O_(v)`. -/
theorem full_quasiCompact : QuasiCompact P.fullModel.structureMorphism :=
  P.carrier.quasiCompact_model

/-- The full member has the extension property at the smooth test class (the
smooth-test-class restriction of [Va3, 3.2.3 3)]).  This is a theorem of the
carrier, by pro-étale descent from the level-wise extension clause — it is
never assumed. -/
theorem full_extensionProperty :
    ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      P.fullModel.structureMorphism :=
  P.carrier.model_extensionProperty

/-! ## The finite member `𝓜/H^p_fine` -/

/-- **The finite member of the pair**: the compact-open quotient
`𝓜/H^p_fine` of [Va3, 3.2.3 2)], which is exactly the ambient model of the live
production. -/
abbrev finiteModel : IntegralModelScheme (basePrime p hp).localRing :=
  productionBaseModel P.carrier

/-- The compact open subgroup at which the finite member is taken. -/
abbrev level : CompactOpenSubgroup (primeToPGroup p hp) := P.carrier.fineLevel

/-- **[Va3, 3.2.3 2)]: the finite member is smooth over `Spec O_(v)`.**  This is
where Mathlib's `Smooth` belongs, and the only place the live production uses
it. -/
theorem finite_smooth : Smooth P.finiteModel.structureMorphism :=
  productionBaseModel_smooth P.carrier

/-- [Va3, 3.2.3 2)]: the finite member is locally of finite type over
`Spec O_(v)`. -/
theorem finite_locallyOfFiniteType : LocallyOfFiniteType P.finiteModel.structureMorphism :=
  P.carrier.isSmoothTower.locallyOfFiniteType (fineLevel_le_baseLevel P.carrier)

/-- [Va3, 3.2.3 2)] / [Va3, 6.2.3]: the finite member is quasi-compact over
`Spec O_(v)`; with the previous theorem it is of finite type. -/
theorem finite_quasiCompact : QuasiCompact P.finiteModel.structureMorphism :=
  productionBaseModel_quasiCompact P.carrier

/-- [Va3, 3.2.3 1)] through the projection: the finite member is surjective onto
`Spec O_(v)`. -/
theorem finite_surjective : Surjective P.finiteModel.structureMorphism :=
  productionBaseModel_surjective P.carrier

/-- [Va3, 3.2.2 1)], [Pur, Prop. 4.1] (Faltings): the finite member is an admissible
healthy regular test scheme.  This is what a finite level may be used *for*; it
is **not** the statement that a finite level *has* the extension property, which
`StandardModularLevelThreeNoExtensionProperty` refutes at the level-three
level. -/
theorem finite_isHealthyRegular :
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass
      ((basePrime p hp).localRing)).IsHealthyRegular P.finiteModel.structureMorphism :=
  P.carrier.level_isHealthyRegular (fineLevel_le_baseLevel P.carrier)

/-- **[Va3, 3.2.3 2)]: the finite-étale transition data.**  For compact open
levels `H^p_fine ⊆ H₂ ⊆ H₁ ⊆ H₀` the transition `𝓜/H₂ ⟶ 𝓜/H₁` is finite, étale
and surjective. -/
theorem transition_finiteEtale {H₁ H₂ : CompactOpenSubgroup (primeToPGroup p hp)}
    (h : H₂.toSubgroup ≤ H₁.toSubgroup)
    (h₁ : H₁.toSubgroup ≤ P.carrier.baseLevel.toSubgroup) :
    Etale (P.carrier.levels.transition h) ∧ IsFinite (P.carrier.levels.transition h) ∧
      Surjective (P.carrier.levels.transition h) :=
  ⟨P.carrier.isSmoothTower.etale h h₁, P.carrier.isSmoothTower.finite h h₁,
    P.carrier.isSmoothTower.surjective h h₁⟩

/-! ## The bridge `𝓜 ⟶ 𝓜/H^p_fine` -/

/-- **The bridge of the pair**: the actual quotient projection
`𝓜 ⟶ 𝓜/H^p_fine` ([Va3, 3.2.3 2)]). -/
abbrev projection : P.fullModel.carrier ⟶ P.finiteModel.carrier :=
  (P.carrier.levels P.carrier.fineLevel).proj

/-- The bridge is a morphism over the arithmetic base: the structure morphism of
the finite member pulls back to that of the full member. -/
@[reassoc]
theorem projection_structMor :
    P.projection ≫ P.finiteModel.structureMorphism = P.fullModel.structureMorphism :=
  (P.carrier.levels P.carrier.fineLevel).proj_structMor

/-- The bridge is invariant under the compact open subgroup `H^p_fine`
([Va3, 3.2.3 2)]). -/
theorem projection_invariant (g : primeToPGroup p hp) (hg : g ∈ P.level.toSubgroup) :
    (P.fullAction g).toHom ≫ P.projection = P.projection :=
  (P.carrier.levels P.carrier.fineLevel).isQuotient.invariant g hg

/-- **The finite member really is the quotient.**  The projection carries the
universal property of `𝓜/H^p_fine`, so no separate comparison isomorphism is
needed anywhere: this universal property *is* the comparison. -/
theorem projection_isQuotient :
    IsFiniteLevelQuotient P.fullAction P.level.toSubgroup P.projection :=
  (P.carrier.levels P.carrier.fineLevel).isQuotient

/-- The universal property in usable form: an `H^p_fine`-invariant morphism out
of the full member factors uniquely through the finite member. -/
theorem projection_universal {Z : Scheme.{0}} (g : P.fullModel.carrier ⟶ Z)
    (hg : ∀ γ ∈ P.level.toSubgroup, (P.fullAction γ).toHom ≫ g = g) :
    ∃! h : P.finiteModel.carrier ⟶ Z, P.projection ≫ h = g :=
  (P.carrier.levels P.carrier.fineLevel).isQuotient.universal g hg

/-- **[Va3, 6.2.3] about the ambient object, at the right objects**: the full
member is a pro-étale cover of the base level, and it is the *finite* member
that is smooth, locally of finite type and quasi-compact over `Spec O_(v)`.
No `Smooth 𝓜` is involved. -/
theorem proEtaleCoverOfSmoothQuasiCompact :
    ProEtale.IsVasiuProEtaleCover (P.carrier.levels P.carrier.baseLevel).proj ∧
      Smooth P.finiteModel.structureMorphism ∧
      QuasiCompact P.finiteModel.structureMorphism ∧
      LocallyOfFiniteType P.finiteModel.structureMorphism ∧
      P.projection ≫ P.finiteModel.structureMorphism = P.fullModel.structureMorphism :=
  ⟨P.carrier.isProEtaleAtBaseLevel', P.finite_smooth, P.finite_quasiCompact,
    P.finite_locallyOfFiniteType, P.projection_structMor⟩

/-! ## The guard: the two members must not be confused -/

/-- **The finite member's smoothness may not be transported to the full
member.**  If the prime-to-`p` action is non-discrete then `Smooth 𝓜` is false,
while `Smooth 𝓜/H^p_fine` is a theorem (`finite_smooth`).  This is the permanent
reason the ambient interface has to be a pair. -/
theorem not_smooth_fullModel
    (hne : ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
      H.toSubgroup ≤ P.carrier.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (P.fullAction h).toHom ≠ 𝟙 P.fullModel.carrier) :
    ¬ Smooth P.fullModel.structureMorphism := by
  letI := P.carrier.topGroup
  exact fun hsm => FullHeckeICM.FullPrimeToPICM.not_smooth_model P.carrier.toFull hne hsm

/-- **Both halves of the separation at once**: the full member satisfies the
source-faithful full-object predicate while the finite member is Mathlib
smooth, and — under a non-discrete action — the full member is not. -/
theorem separation [Fact p.Prime]
    (hne : ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
      H.toSubgroup ≤ P.carrier.baseLevel.toSubgroup →
      ∃ h ∈ H.toSubgroup, (P.fullAction h).toHom ≠ 𝟙 P.fullModel.carrier) :
    ((actualModularBoundary
        (exactModularGenericPackage p hp five_le_p)).IsFullPrimeToPCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) P.fullModel) ∧
      Smooth P.finiteModel.structureMorphism ∧ ¬ Smooth P.fullModel.structureMorphism :=
  ⟨P.full_isFullPrimeToPCanonicalModel, P.finite_smooth, P.not_smooth_fullModel hne⟩

/-! ## The generic form of the pair -/

/-- **The modular ambient pair is an instance of the generic ambient pair**
`FullHeckeICM.FullAmbientPair`: the full object of [Va3, 3.2.3 1)] together
with a compact open level below the base level of [Va3, 3.2.3 2)] and the
generic identification.  Nothing modular is used in the generic interface; the
modular index only fixes the group, the arithmetic base and the generic
object. -/
def toFullAmbientPair [Fact p.Prime] :
    FullHeckeICM.FullAmbientPair (primeToPGroup p hp) ((basePrime p hp).localRing)
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      (adjointGenericObject p hp five_le_p).carrier
      (adjointGenericObject p hp five_le_p).structureMorphism where
  topGroup := P.carrier.topGroup
  full := P.carrier.toFull
  level := P.carrier.fineLevel
  level_le := fineLevel_le_baseLevel P.carrier
  genericIso := P.fullGenericIso
  genericIso_over := P.fullGenericIso_over

/-- The generic pair's finite member is the modular finite member `𝓜/H^p_fine`,
and its full member is `𝓜`. -/
theorem toFullAmbientPair_members [Fact p.Prime] :
    (P.toFullAmbientPair).fullModel = P.fullModel.carrier ∧
      (P.toFullAmbientPair).finiteModel = P.finiteModel.carrier ∧
      (P.toFullAmbientPair).projection = P.projection :=
  ⟨rfl, rfl, rfl⟩

/-- **The prime-to-`p` action descends to the finite member, for every element
normalising the production level** ([Va3, 3.2.3 1), 2)]).

This is the exact compatibility between the two members of the pair that the
6.2.3 assembly needs of the ambient Hecke action, and it is proved from the
universal property of the quotient alone: **no extension property of a finite
level and no smoothness of the full object is used**. -/
theorem exists_descendedAction [Fact p.Prime] (γ : primeToPGroup p hp)
    (hγ : ∀ h ∈ P.level.toSubgroup, γ * h * γ⁻¹ ∈ P.level.toSubgroup)
    (hγ' : ∀ h ∈ P.level.toSubgroup, γ⁻¹ * h * γ⁻¹⁻¹ ∈ P.level.toSubgroup) :
    ∃ a : AutOver P.finiteModel.structureMorphism,
      P.projection ≫ a.toHom = (P.fullAction γ).toHom ≫ P.projection :=
  ⟨P.toFullAmbientPair.descendedAutOver γ hγ hγ',
    P.toFullAmbientPair.projection_descendedAutOver γ hγ hγ'⟩

end ModularAmbientPair

/-! ## The live production over the ambient pair -/

namespace ActualModularProductionInput

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime] {five_le_p : 5 ≤ p}
  (P : ModularAmbientPair p hp five_le_p)

omit [Fact p.Prime] in
/-- **The ambient clause of the live production, over the pair.**

The production's ambient object is the pair's **finite** member, so

* smoothness is `ModularAmbientPair.finite_smooth` ([Va3, 3.2.3 2)]);
* surjectivity is `ModularAmbientPair.finite_surjective`;
* quasi-compactness (Va3 6.2.3's clause about its ambient) is
  `ModularAmbientPair.finite_quasiCompact`;

and what remains are the two genuine source items at that index: the generic
identification `e`, `he` of [Va3, 3.2.3 1)] and the smooth-test-class extension
property `hep` of the finite member ([Va3, 3.2.3 3)] read at a finite level —
not a source clause, see audit item 2a).  Neither is a smoothness assumption on
the full object. -/
theorem ambientClause_ofAmbientPair
    (e : ICMGeometry.genericFibre P.finiteModel.structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
    (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct P.finiteModel.structureMorphism)
    (hep : ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      P.finiteModel.structureMorphism) :
    (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) P.finiteModel :=
  baseModel_isICM_of_genericIso_of_extensionProperty P.carrier e he hep

variable
  (e : ICMGeometry.genericFibre P.finiteModel.structureMorphism ≅
      (adjointGenericObject p hp five_le_p).carrier)
  (he : e.hom ≫ (adjointGenericObject p hp five_le_p).structureMorphism =
      ICMGeometry.genericFibreStruct P.finiteModel.structureMorphism)
  (hep : ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
      P.finiteModel.structureMorphism)
  (coverPresentation :
      CoverModelPresentation (actualModularBoundary (exactModularGenericPackage p hp five_le_p))
        five_le_p P.finiteModel (ambientClause_ofAmbientPair P e he hep))
  (toBase_etale : Etale coverPresentation.toBase)
  (toBase_surjective : Surjective coverPresentation.toBase)
  (coverModel_isICM :
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverPresentation.model)
  (coverModel_connected : ConnectedSpace coverPresentation.model.carrier)

/-- **The modular production datum over the ambient pair.**

The ambient object of the production is the pair's finite member
`𝓜/H^p_fine`, so every finite-type consumer downstream — the strict-henselization
component geometry of [Va3, 6.2.3] and the smoothness clause for the compact
quotient `𝒞_p/𝒽₀` — is fed a smooth scheme of finite type, exactly as
[Va3, 3.2.3 2)] intends.  The full member stays available, with its extension
property, its faithful flatness, its quasi-compactness and its whole
prime-to-`p` action, as `ModularAmbientPair.full_isFullPrimeToPCanonicalModel`. -/
def ofAmbientPair : ActualModularProductionInput p hp five_le_p :=
  ofPrimeToP P.carrier (ambientClause_ofAmbientPair P e he hep) coverPresentation
    toBase_etale toBase_surjective coverModel_isICM coverModel_connected

omit [Fact p.Prime] in
/-- **Bridge**: the ambient object of the pair-based production is the pair's
finite member, not the full object. -/
theorem ofAmbientPair_baseModel :
    (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
      coverModel_isICM coverModel_connected).baseModel = P.finiteModel := rfl

omit [Fact p.Prime] in
/-- **Part C, consumers 1 and 2**: the ambient object which the live production
hands to the strict-henselization component geometry and to Va3 6.2.3's
compact-quotient smoothness clause is smooth of finite type over `Spec O_(v)`,
*because it is the finite member of the pair* — [Va3, 3.2.3 2)], not an
assumption about the pro-object. -/
theorem ofAmbientPair_baseModel_finiteTypeGeometry :
    Smooth (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
        coverModel_isICM coverModel_connected).baseModel.structureMorphism ∧
      LocallyOfFiniteType (ofAmbientPair P e he hep coverPresentation toBase_etale
        toBase_surjective coverModel_isICM coverModel_connected).baseModel.structureMorphism ∧
      QuasiCompact (ofAmbientPair P e he hep coverPresentation toBase_etale
        toBase_surjective coverModel_isICM coverModel_connected).baseModel.structureMorphism :=
  ⟨P.finite_smooth, P.finite_locallyOfFiniteType, P.finite_quasiCompact⟩

/-- **The honest modular M1 witness over the ambient pair.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (the transfer
proposition), fed by [Va3, Lemma 6.2.3] at the corrected compact open subgroup
`H₀⁺ = ⟨K(3), δ⟩`.

Its ambient inputs are the two clauses at the finite member, [Va3, 3.2.3 1)]
and the smooth-test-class extension property ([Va3, 3.2.3 3)] read at a finite
level — not a source clause, see audit item 2a); there is **no** smoothness
hypothesis on the full prime-to-`p` object. -/
def honestM1WitnessOfAmbientPair :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected
        (ofAmbientPair P e he hep coverPresentation toBase_etale toBase_surjective
          coverModel_isICM coverModel_connected).transferData.hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) :=
  honestM1WitnessCorrectedResidual P.carrier e he hep coverPresentation toBase_etale
    toBase_surjective coverModel_isICM coverModel_connected

/-- **The public Target-M endpoint over the ambient pair — with no `Smooth` on
the full prime-to-`p` object.**

Informal source: `Vasiu_integral_models_streamlined.tex`, §8 (GST 8.2.4's
preabelian transfer), fed by [Va3, Lemma 6.2.3].

Compare `targetMConclusion_ofFullObject`, whose ambient hypotheses were the
source-faithful full-object clause **and** `Smooth 𝓜`.  Here the ambient is the
explicit pair: the full object carries flatness, quasi-compactness, the
prime-to-`p` action and the extension property
(`ModularAmbientPair.full_isFullPrimeToPCanonicalModel`, a theorem), the finite
member carries Mathlib smoothness and finite type
(`ModularAmbientPair.finite_smooth`, a theorem), and the residual source clauses
are the generic identification and the extension property **at the finite
level**. -/
theorem targetMConclusion_ofAmbientPair :
    TargetMConclusion
      (honestM1WitnessOfAmbientPair P e he hep coverPresentation toBase_etale
        toBase_surjective coverModel_isICM coverModel_connected).input.toSpineInput :=
  targetMConclusion_ofPrimeToPResidual P.carrier e he hep coverPresentation toBase_etale
    toBase_surjective coverModel_isICM coverModel_connected

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ModularAmbientPair.full_isFullPrimeToPCanonicalModel
#print axioms VasiuICM.StandardModularActualProduction.ModularAmbientPair.finite_smooth
#print axioms
  VasiuICM.StandardModularActualProduction.ModularAmbientPair.proEtaleCoverOfSmoothQuasiCompact
#print axioms VasiuICM.StandardModularActualProduction.ModularAmbientPair.separation
#print axioms VasiuICM.StandardModularActualProduction.ModularAmbientPair.toFullAmbientPair
#print axioms
  VasiuICM.StandardModularActualProduction.ModularAmbientPair.exists_descendedAction
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ofAmbientPair
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.ofAmbientPair_baseModel_finiteTypeGeometry
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetMConclusion_ofAmbientPair
