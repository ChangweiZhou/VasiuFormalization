import RequestProject.Vasiu.StandardModularGenericBoundary
import RequestProject.Conditional.HeckeEquivariantICM
import RequestProject.Conditional.FullPrimeToPHeckeICM
import RequestProject.Conditional.LevelProjectionProEtale

/-!
# The modular prime-to-`p` integral canonical model, with its compact-open tower

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): "An integral model of `Sh_H(G,X)` over `O` is
  a faithfully flat scheme `𝓜` over `O` together with a `G(𝔸_f^p)`-continuous
  action and a `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`."
* `Va3_src/Va3_2003.tex`, 3.2.3 2): "there is a compact open subgroup `H₀` of
  `G(𝔸_f^p)` such that for any inclusion `H₂ ⊂ H₁` of compact open subgroups of
  `H₀`, the natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism between
  smooth schemes of finite type over `O`."
* `Va3_src/Va3_2003.tex`, 3.2.3 6): an integral canonical model is a smooth
  integral model having the extension property.
* `Vasiu_integral_models_streamlined.tex`, §3: the same three clauses.

## Why this module exists

`StandardModularLevelThreeNoExtensionProperty` proves that the **fine
level-three modular scheme does not have the extension property**.  It is
therefore *not* Va3's `𝓜`: it is one of the finite-level quotients `𝓜/H^p`.
Consequently a modular production that obtains its base integral canonical model
from `Va3LevelThreeExtensionProperty` is not source-faithful — the hypothesis it
consumes is refuted.

This module introduces the source-faithful carrier instead.
`ModularPrimeToPICM` is the **full prime-to-`p` object**: an actual scheme over
`Spec O_(v)` with

* an actual action of the actual prime-to-`p` point group
  `G^ad(𝔸_f^p)` (`primeToPGroup`) by actual automorphisms over `Spec O_(v)`;
* an actual system of actual finite-level quotients `𝓜/H^p`, indexed by the
  **actual compact open subgroups** of that group (`FiniteLevelSystem`);
* an actual base level `H₀` below which the quotients are actually smooth of
  finite type and the actual transitions are actually finite étale surjective
  (`IsSmoothLevelTower`, [Va3, 3.2.3 2)]);
* the actual integral-canonical-model clauses for the **full** model
  ([Va3, 3.2.3 6)]): smoothness, surjectivity and the extension property;
* the actual identification of one distinguished finite-level quotient with the
  integral fine level-three model — that is, `Y(3)` enters only as a
  compact-open quotient `𝓜/H^p(3)`, never as `𝓜`;
* an actual anti-vacuity witness: an actual group element of the level-three
  level which actually moves the projection to a finer level.

From this datum everything the older production selected is *derived*:

* `toEquivariantICM` — the actual `HeckeICM.EquivariantIntegralCanonicalModelData`,
  i.e. the strong Hecke-equivariant layer of the repository, with its generic
  action **constructed** (`inducedGenericAction`) rather than chosen;
* `heckeEtaleTower` — the actual `FiniteEtaleTower` of `finiteEtaleTowerBelow`,
  whose index type is literally `{H : CompactOpenSubgroup Γ // H ≤ H₀}`;
* `baseTower` — the legacy `FiniteLevelTower` carrier, now *derived* from the
  compact-open system instead of being caller-selected, together with
  `baseTower_isNonconstant`, proved from the anti-vacuity witness through the
  general criterion `transition_not_isIso_of_moved_projection`;
* `heckeBoundary`, `heckeBoundary_baseModel_isICM` — the modular
  model-geometry boundary whose generic Shimura variety is the generic fibre of
  the **full** model, at which the full model is an integral canonical model
  with no extension-property input about any finite level.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularHeckePrimeToPModel

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularIntegralLevelThreeProduction
open StandardModularGenericBoundary

/-! ## 1. A general criterion for a nonconstant compact-open tower -/

/-- **A transition of finite-level quotients that forgets a group element is not
an isomorphism.**

If `H₁ ⊆ H₂` are compact open levels and some `γ ∈ H₂` actually moves the
projection `𝓜 → 𝓜/H₁`, then the natural morphism `𝓜/H₁ → 𝓜/H₂` of
[Va3, 3.2.3 2)] is not an isomorphism: the projection to `𝓜/H₂` is
`γ`-invariant, so an isomorphic transition would make the projection to `𝓜/H₁`
`γ`-invariant as well.

This is the honest replacement for the ad-hoc nonconstancy witnesses of earlier
towers: it derives nonconstancy of the tower from nontriviality of the actual
prime-to-`p` action. -/
theorem transition_not_isIso_of_moved_projection
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{0}} {f : M ⟶ S}
    {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)
    {H₁ H₂ : CompactOpenSubgroup Γ} (h : H₁.toSubgroup ≤ H₂.toSubgroup)
    (γ : Γ) (hγ : γ ∈ H₂.toSubgroup)
    (hne : (ρ γ).toHom ≫ (D H₁).proj ≠ (D H₁).proj) :
    ¬ IsIso (D.transition h) := by
  intro hiso
  refine hne ?_
  haveI := hiso
  refine (cancel_mono (D.transition h)).mp ?_
  calc ((ρ γ).toHom ≫ (D H₁).proj) ≫ D.transition h
      = (ρ γ).toHom ≫ (D H₂).proj := by
        rw [Category.assoc, D.proj_transition h]
    _ = (D H₂).proj := (D H₂).isQuotient.invariant γ hγ
    _ = (D H₁).proj ≫ D.transition h := (D.proj_transition h).symm

/-! ## 2. The actual prime-to-`p` point group of the modular adjoint group -/

/-- **The actual prime-to-`p` group `G^ad(𝔸_f^p)` of the modular data.**  This is
the group that acts on Va3's integral canonical model `𝓜` in [Va3, 3.2.3 1)],
and whose compact open subgroups index the finite-level tower of
[Va3, 3.2.3 2)]. -/
abbrev primeToPGroup (p : ℕ) (hp : p.Prime) : Type :=
  ModularCurveShimura.adjointGroup.Points (RationalAwayFromPAdeleRing p hp)

/-- The coordinate-evaluation topology on `G^ad(𝔸_f^p)`, i.e. the topology in
which `AwayFromPLevel.IsCompactOpen` is stated. -/
instance primeToPTopology (p : ℕ) (hp : p.Prime) :
    TopologicalSpace (primeToPGroup p hp) :=
  AffineGroupHopf.Points.evaluationTopology ModularCurveShimura.adjointGroup
    (RationalAwayFromPAdeleRing p hp)

/-! ## 3. The modular prime-to-`p` integral canonical model -/

/-- **Va3's integral canonical model of the modular adjoint quadruple, as the
full prime-to-`p` object** ([Va3, 3.2.3 1), 2), 6)]).

Every field is an actual object or an actual theorem-shaped clause of the
source; nothing here is a finite-level statement about the fine level-three
modular curve, whose extension property is refuted in
`StandardModularLevelThreeNoExtensionProperty`.  The fine level-three model
appears only through `levelThreeIso`, as the compact-open quotient
`𝓜/H^p(3)`. -/
structure ModularPrimeToPICM (p : ℕ) (hp : p.Prime) where
  /-- [Va3, §2.1, p. 670]: the acting prime-to-`p` group is a topological
  group. -/
  [topGroup : IsTopologicalGroup (primeToPGroup p hp)]
  /-- [Va3, §2.1, p. 670]: it is locally compact. -/
  [locallyCompact : LocallyCompactSpace (primeToPGroup p hp)]
  /-- [Va3, §2.1, p. 670]: it is totally discontinuous. -/
  [totallyDisconnected : TotallyDisconnectedSpace (primeToPGroup p hp)]
  /-- **`𝓜`**: the actual full integral model over `Spec O_(v)`. -/
  model : IntegralModelScheme (basePrime p hp).localRing
  /-- **The actual `G^ad(𝔸_f^p)`-action on `𝓜`** ([Va3, 3.2.3 1)]). -/
  action : HeckeAction (primeToPGroup p hp) model.structureMorphism
  /-- **The actual finite-level quotients `𝓜/H^p`**, one for each actual compact
  open prime-to-`p` level, each with its actual universal property. -/
  levels : FiniteLevelSystem action
  /-- **The actual base level `H₀`** of [Va3, 3.2.3 2)]. -/
  baseLevel : CompactOpenSubgroup (primeToPGroup p hp)
  /-- **[Va3, 3.2.3 2)]** below `H₀`: smooth quotients of finite type, finite
  étale surjective transitions. -/
  isSmoothTower : IsSmoothLevelTower levels baseLevel
  /-- **[Va3, 3.2.3 1)]**: the full model is actually surjective onto
  `Spec O_(v)`; with flatness (the theorem `model_flat`) this is "faithfully flat". -/
  model_surjective : Surjective model.structureMorphism
  /-- **`𝓜 = lim_{H^p} 𝓜/H^p`**: the projective-limit half of [Va3, 3.2.3 2)],
  as an actual universal property.  It is this clause, not Mathlib smoothness of
  the limit, that the source attaches to the full object. -/
  isLimitOfLevels : ∀ ⦃Z : Scheme.{0}⦄
      (g : ∀ H : CompactOpenSubgroup (primeToPGroup p hp), Z ⟶ (levels H).Q),
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup (primeToPGroup p hp)⦄
        (h : H₁.toSubgroup ≤ H₂.toSubgroup), g H₁ ≫ levels.transition h = g H₂) →
    ∃! v : Z ⟶ model.carrier, ∀ H, v ≫ (levels H).proj = g H
  /-- **The level-wise extension clause** — the only classical input of the
  extension property of the full object at the smooth test class (the
  smooth-test-class restriction of [Va3, 3.2.3 3)]; the source's test class is
  the larger healthy-regular class).

  For every healthy regular test scheme `Y` over `O_(v)` and every `K`-morphism
  `u : Y_K ⟶ 𝓜_K` into the generic fibre of the **full** object, the induced
  `K`-morphism into each finite level extends uniquely to an `O_(v)`-morphism
  `Y ⟶ 𝓜/H^p`.

  This is *not* the extension property of a finite level, which
  `StandardModularLevelThreeNoExtensionProperty` refutes for `𝓜/H^p(3)`: only
  those finite-level `K`-morphisms which come from the full object have to
  extend.  Modularly it is the classical statement that an elliptic curve over
  `K` with full prime-to-`p` level structure has good reduction
  (Néron–Ogg–Šafarevič). -/
  levelwiseExtension : ∀ ⦃Y : Scheme.{0}⦄ (fY : Y ⟶ ICMGeometry.baseScheme (basePrime p hp).localRing),
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass
      (basePrime p hp).localRing).IsHealthyRegular fY →
    ∀ u : ICMGeometry.genericFibre fY ⟶ ICMGeometry.genericFibre model.structureMorphism,
      u ≫ ICMGeometry.genericFibreStruct model.structureMorphism =
        ICMGeometry.genericFibreStruct fY →
      ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
        ∃! v : {v : Y ⟶ (levels H).Q // v ≫ (levels H).structMor = fY},
          ICMGeometry.genericFibreMap v.1 v.2 =
            u ≫ ICMGeometry.genericFibreMap (levels H).proj (levels H).proj_structMor
  /-- The actual compact open prime-to-`p` level `H^p(3)` of the production. -/
  levelThree : CompactOpenSubgroup (primeToPGroup p hp)
  /-- It lies below the base level of [Va3, 3.2.3 2)]. -/
  levelThree_le : levelThree.toSubgroup ≤ baseLevel.toSubgroup
  /-- **The fine level-three modular model is the compact-open quotient
  `𝓜/H^p(3)`** — a finite-level comparison object, not `𝓜`. -/
  levelThreeIso : (levels levelThree).Q ≅ (modularIntegralLevelThreeModel p hp).carrier
  /-- That identification is one of `O_(v)`-schemes. -/
  levelThreeIso_over : levelThreeIso.hom ≫
      (modularIntegralLevelThreeModel p hp).structureMorphism = (levels levelThree).structMor
  /-- An actual strictly finer compact open prime-to-`p` level. -/
  fineLevel : CompactOpenSubgroup (primeToPGroup p hp)
  /-- It is contained in the level-three level. -/
  fineLevel_le : fineLevel.toSubgroup ≤ levelThree.toSubgroup
  /-- **Anti-vacuity**: an actual element of the level-three level which is not
  yet invisible at the finer level. -/
  witness : primeToPGroup p hp
  /-- The witness lies in the level-three level. -/
  witness_mem : witness ∈ levelThree.toSubgroup
  /-- The witness actually moves the projection to the finer level. -/
  witness_moves : (action witness).toHom ≫ (levels fineLevel).proj ≠ (levels fineLevel).proj

-- Mathlib v4.31 (Lean 4.31) rejects these as instances: their structure argument
-- `self` can never be found by instance search, so they never fired under 4.28 either.
-- attribute [instance] ModularPrimeToPICM.topGroup ModularPrimeToPICM.locallyCompact
--   ModularPrimeToPICM.totallyDisconnected

/-- The modular reflex-prime local ring is a discrete valuation ring: it is
ring-isomorphic to `ℤ_(p)`, the localization of the Dedekind domain `ℤ` at the
nonzero prime `(p)`. -/
instance modularLocalRing_isDVR (p : ℕ) (hp : p.Prime) :
    IsDiscreteValuationRing ((basePrime p hp).localRing) := by
  haveI : IsDiscreteValuationRing (IntLocalizedAt p hp) := by
    refine IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
      (P := intPrimeIdeal p hp) ?_ (IntLocalizedAt p hp)
    intro h
    have hmem : (p : ℤ) ∈ intPrimeIdeal p hp :=
      Ideal.subset_span (by simp)
    rw [h] at hmem
    have hzero : (p : ℤ) = 0 := by simpa using! hmem
    exact hp.ne_zero (by exact_mod_cast hzero)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (StandardModularIntegralComponentBase.modularBasePrimeRingEquiv p hp).symm

namespace ModularPrimeToPICM

variable {p : ℕ} {hp : p.Prime} (X : ModularPrimeToPICM p hp)

/-! ### The pro-étale clause and flatness, as theorems -/

/-- **[Va3, 3.2.3 2)], pro-étale formulation**, at the actual modular object, as a
theorem: `𝓜` is the limit of its compact-open quotients (`isLimitOfLevels`) and the
tower below `H₀` is finite étale (`isSmoothTower`), so `𝓜 ⟶ 𝓜/H₀` is the limit of
that tower, flat and surjective (`FiniteLevel.isVasiuProEtaleCover_proj`).  Until
2026-09-24 this was the carrier field `isProEtaleAtBaseLevelData`. -/
theorem isProEtaleAtBaseLevel' :
    ProEtale.IsVasiuProEtaleCover (X.levels X.baseLevel).proj := by
  haveI := X.topGroup
  exact FiniteLevel.isVasiuProEtaleCover_proj X.levels X.isSmoothTower
    (fun _ g hg => X.isLimitOfLevels g hg)

/-- **[Va3, 3.2.3 1)]: the full model is flat over `Spec O_(v)`**, as a theorem: `𝓜 ⟶
Spec O_(v)` factors as the pro-étale cover `𝓜 ⟶ 𝓜/H₀` (flat) followed by the smooth
structure morphism of `𝓜/H₀`.  With `model_surjective` this is "faithfully flat".  Until
2026-09-24 this was a carrier field. -/
theorem model_flat : Flat X.model.structureMorphism := by
  rw [← (X.levels X.baseLevel).proj_structMor]
  haveI : Flat (X.levels X.baseLevel).proj := X.isProEtaleAtBaseLevel'.flat
  haveI : Smooth (X.levels X.baseLevel).structMor := X.isSmoothTower.smooth (le_refl _)
  infer_instance

/-! ### The full prime-to-`p` object, and its extension property as a theorem -/

/-- **The modular datum is an actual full prime-to-`p` Hecke integral canonical
model** in the source-facing sense `FullHeckeICM.FullPrimeToPICM`: smoothness is
required of the finite quotients `𝓜/H^p` ([Va3, 3.2.3 2)]) and *not* of the full
object, and the extension property is not a field but a consequence of the
projective-limit clause and the level-wise extension clause. -/
def toFull : FullHeckeICM.FullPrimeToPICM (primeToPGroup p hp)
    ((basePrime p hp).localRing)
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass _) where
  model := X.model.carrier
  modelStructure := X.model.structureMorphism
  model_surjective := X.model_surjective
  model_flat := X.model_flat
  action := X.action
  levels := X.levels
  baseLevel := X.baseLevel
  isSmoothTower := X.isSmoothTower
  isProEtaleAtBaseLevel := X.isProEtaleAtBaseLevel'
  isLimitOfLevels := fun ⦃_Z⦄ g hg => X.isLimitOfLevels g hg
  levelwiseExtension := fun ⦃_Y⦄ fY hY u hu H => X.levelwiseExtension fY hY u hu H

/-- **The smooth-test-class restriction of [Va3, 3.2.3 3)] for the actual full
prime-to-`p` modular object, as a theorem.**

The extension property of `𝓜` is *proved*, not assumed: it follows from the two
source clauses `isLimitOfLevels` (`𝓜` is the projective limit of its compact-open
quotients) and `levelwiseExtension`, by the pro-étale descent theorem
`ProEtaleEP.hasExtensionProperty_of_levelwise`.

This is compatible with
`StandardModularLevelThreeNoExtensionProperty.not_va3LevelThreeExtensionProperty`:
the refuted statement is the extension property of the finite quotient
`𝓜/H^p(3)`, which is *not* used here. -/
theorem model_extensionProperty : ICMGeometry.HasExtensionProperty
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
    X.model.structureMorphism :=
  X.toFull.model_extensionProperty

/-! ### The strong Hecke-equivariant layer -/

/-- **The full prime-to-`p` model is an integral canonical model of its own
generic fibre in the repository's finite-level sense** ([Va3, 3.2.3 6)]), *once a
Mathlib smoothness hypothesis is supplied for the full object*.

Source-fidelity note: [Va3, 3.2.3 2)] asserts smoothness of the finite-level
quotients `𝓜/H^p` (the field `isSmoothTower`), not of the projective limit,
which is not of finite presentation.  `ICMGeometry.IsIntegralCanonicalModel`
contains Mathlib's `Smooth`, so it can only be applied to the full object after
that strengthening is assumed; the hypothesis is therefore explicit here instead
of being a field of `ModularPrimeToPICM`. -/
theorem isICM_of_smooth (hsm : Smooth X.model.structureMorphism) :
    ICMGeometry.IsIntegralCanonicalModel
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
    X.model.structureMorphism
    (ICMGeometry.genericFibreStruct X.model.structureMorphism)
    (Iso.refl (ICMGeometry.genericFibre X.model.structureMorphism)) where
  smooth := hsm
  surjective := X.model_surjective
  genericIso_over := Category.id_comp _
  extensionProperty := X.model_extensionProperty

/-- The geometric core of [Va3, 3.2.3 6)] carried by the modular prime-to-`p`
model: the actual DVR `O_(v)`, the actual generic variety `𝓜_K`, the actual
model `𝓜`, and the actual integral-canonical-model clauses. -/
def core (hsm : Smooth X.model.structureMorphism) :
    ICMGeometry.IntegralCanonicalModelData.{0} where
  baseRing := (basePrime p hp).localRing
  testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass _
  genericVariety := ICMGeometry.genericFibre X.model.structureMorphism
  genericStructure := ICMGeometry.genericFibreStruct X.model.structureMorphism
  model := X.model.carrier
  modelStructure := X.model.structureMorphism
  genericIso := Iso.refl _
  isICM := X.isICM_of_smooth hsm

/-- **The modular prime-to-`p` model is an actual Hecke-equivariant integral
canonical model** in the sense of `HeckeICM.EquivariantIntegralCanonicalModelData`
([Va3, 3.2.3 1), 2), 6)]).

The generic action is not an extra choice: it is the action induced from the
model, and the equivariance clause of [Va3, 3.2.3 1)] is the theorem
`HeckeICM.inducedGenericAction_equivariant`. -/
def toEquivariantICM (hsm : Smooth X.model.structureMorphism) :
    HeckeICM.EquivariantIntegralCanonicalModelData.{0, 0} where
  core := X.core hsm
  levelGroup := primeToPGroup p hp
  topGroup := X.topGroup
  locallyCompact := X.locallyCompact
  totallyDisconnected := X.totallyDisconnected
  action := X.action
  genericAction := HeckeICM.inducedGenericAction (Iso.refl _) (by simp [core]) X.action
  genericIso_equivariant := fun γ =>
    HeckeICM.inducedGenericAction_equivariant (Iso.refl _) (by simp [core]) X.action γ
  levels := X.levels
  baseLevel := X.baseLevel
  isSmoothTower := X.isSmoothTower

@[simp] theorem toEquivariantICM_model (hsm : Smooth X.model.structureMorphism) :
    (X.toEquivariantICM hsm).model = X.model.carrier := rfl

@[simp] theorem toEquivariantICM_levelGroup (hsm : Smooth X.model.structureMorphism) :
    (X.toEquivariantICM hsm).levelGroup = primeToPGroup p hp := rfl

/-- **The actual pro-étale-shaped finite étale tower of [Va3, 3.2.3 2)]**, whose
index type is literally the set of actual compact open prime-to-`p` subgroups
contained in the base level. -/
def heckeEtaleTower :
    ProEtale.FiniteEtaleTower (X.levels X.baseLevel).Q :=
  letI := X.topGroup
  HeckeICM.finiteEtaleTowerBelow X.levels X.isSmoothTower


/-- **[Va3, 3.2.3 2)], pro-étale formulation** for the modular prime-to-`p`
model: `𝓜` is a pro-étale cover of its finite-level quotient at the base level,
in the repository's actual sense `ProEtale.IsVasiuProEtaleCover`.  This is the
source clause stated at the actual model; it is not assumed by the transfer
production. -/
def IsProEtaleAtBaseLevel (hsm : Smooth X.model.structureMorphism) : Prop :=
  HeckeICM.IsProEtaleAtBaseLevel (X.toEquivariantICM hsm)

theorem isProEtaleAtBaseLevel_iff (hsm : Smooth X.model.structureMorphism) :
    X.IsProEtaleAtBaseLevel hsm ↔
      ProEtale.IsVasiuProEtaleCover ((X.levels X.baseLevel).proj) := Iff.rfl

/-- The transitions of the compact-open tower are actually finite étale
([Va3, 3.2.3 2)]). -/
theorem transition_etale {H₁ H₂ : CompactOpenSubgroup (primeToPGroup p hp)}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) (h₂ : H₂.toSubgroup ≤ X.baseLevel.toSubgroup) :
    Etale (X.levels.transition h) ∧ IsFinite (X.levels.transition h) ∧
      Surjective (X.levels.transition h) :=
  ⟨X.isSmoothTower.etale h h₂, X.isSmoothTower.finite h h₂, X.isSmoothTower.surjective h h₂⟩

/-- **At least one transition of the compact-open tower is not an
isomorphism**: the transition `𝓜/H^p_fine → 𝓜/H^p(3)` forgets the witness. -/
theorem transition_fineLevel_not_isIso :
    ¬ IsIso (X.levels.transition X.fineLevel_le) :=
  transition_not_isIso_of_moved_projection X.levels X.fineLevel_le X.witness
    X.witness_mem X.witness_moves

/-- **The anti-vacuity witness is an actual nontrivial element of the
prime-to-`p` action**: it acts on `𝓜` by an automorphism different from the
identity, since it moves the projection to `𝓜/H^p_fine`. -/
theorem witness_action_ne_one : X.action X.witness ≠ 1 := by
  intro h
  refine X.witness_moves ?_
  rw [h]
  show 𝟙 _ ≫ _ = _
  rw [Category.id_comp]

/-- **The witness is not visible at the finer level**: the projection to
`𝓜/H^p_fine` is invariant under that level, so an element moving it cannot lie
in it. -/
theorem witness_not_mem_fineLevel : X.witness ∉ X.fineLevel.toSubgroup := fun hmem =>
  X.witness_moves ((X.levels X.fineLevel).isQuotient.invariant X.witness hmem)

/-- **The two production levels are actually strictly nested compact open
subgroups** of `G^ad(𝔸_f^p)`: the finer level is properly contained in the
level-three level, the witness lying in the second but not in the first.  Together
with `transition_fineLevel_not_isIso` this is the internal anti-vacuity of the
compact-open tower: an actual strict inclusion of actual compact open levels and
an actual nontrivial element of the actual prime-to-`p` action. -/
theorem fineLevel_lt_levelThree : X.fineLevel.toSubgroup < X.levelThree.toSubgroup :=
  lt_of_le_of_ne X.fineLevel_le (by
    intro h
    exact X.witness_not_mem_fineLevel (by rw [h]; exact X.witness_mem))

/-! ### The derived legacy finite-level tower -/

/-- **The legacy `FiniteLevelTower` carrier, derived from the compact-open
system.**

Its level type is `{H : CompactOpenSubgroup G^ad(𝔸_f^p) // H ⊆ H₀}`, its
quotients are the actual `𝓜/H^p`, and its transitions are the actual natural
morphisms of [Va3, 3.2.3 2)].  Downstream code that still consumes a
`FiniteLevelTower` therefore consumes an object which is *derived* from the
prime-to-`p` model, not one selected by a caller. -/
def baseTower : FiniteLevelTower (basePrime p hp).localRing X.model where
  Level := {H : CompactOpenSubgroup (primeToPGroup p hp) //
    H.toSubgroup ≤ X.baseLevel.toSubgroup}
  levelPreorder :=
    { le := fun i j => (j : CompactOpenSubgroup (primeToPGroup p hp)).toSubgroup ≤
        (i : CompactOpenSubgroup (primeToPGroup p hp)).toSubgroup
      le_refl := fun _ => le_refl _
      le_trans := fun _ _ _ hij hjk => hjk.trans hij }
  levelNonempty := ⟨⟨X.baseLevel, le_refl _⟩⟩
  quotient := fun i =>
    { carrier := (X.levels i.1).Q
      structureMorphism := (X.levels i.1).structMor }
  projection := fun i => (X.levels i.1).proj
  projection_over := fun i => (X.levels i.1).proj_structMor
  transition := fun {_ _} hij => X.levels.transition hij
  transition_etale := fun {i _} hij => X.isSmoothTower.etale hij i.2
  transition_over := fun {_ _} hij => X.levels.transition_structMor hij
  projection_transition := fun {_ _} hij => X.levels.proj_transition hij

/-- **The derived tower is genuinely nonconstant**: the transition from the
finer level to the level-three level is not an isomorphism, by
`transition_fineLevel_not_isIso`.  Unlike the two-level cyclotomic tower this is
a statement about actual compact open prime-to-`p` levels of the actual acting
group. -/
theorem baseTower_isNonconstant : X.baseTower.IsNonconstant :=
  ⟨⟨X.levelThree, X.levelThree_le⟩, ⟨X.fineLevel, X.fineLevel_le.trans X.levelThree_le⟩,
    X.fineLevel_le, X.transition_fineLevel_not_isIso⟩

/-! ### The modular boundary at the full generic object -/

/-- The generic Shimura variety of the modular adjoint quadruple, as carried by
the full prime-to-`p` model: its generic fibre `𝓜_K`. -/
def genericObject :
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp) where
  testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass _
  carrier := ICMGeometry.genericFibre X.model.structureMorphism
  structureMorphism := ICMGeometry.genericFibreStruct X.model.structureMorphism

theorem genericObject_testClass :
    X.genericObject.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing := rfl

/-- **The modular model-geometry boundary of the source-faithful production**:
the boundary whose generic Shimura variety at the modular reflex prime is the
generic fibre of the **full** prime-to-`p` model, rather than a finite-level
modular scheme. -/
def heckeBoundary : ModelGeometryBoundary.{0} boundary :=
  boundaryOfGeneric p hp X.genericObject X.genericObject_testClass

/-- **The full prime-to-`p` model is an integral canonical model at that
boundary**, at every group, level and datum index over the modular reflex
prime — with no extension-property hypothesis about any finite level. -/
theorem heckeBoundary_baseModel_isICM (hsm : Smooth X.model.structureMorphism)
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (Y : boundary.Datum) :
    X.heckeBoundary.IsIntegralCanonicalModel G H Y
      (boundary.reflexField (.adjoint)) (basePrime p hp) X.model := by
  rw [ModelGeometryBoundary.IsIntegralCanonicalModel]
  rw [show X.heckeBoundary.genericShimuraVariety G H Y
      (boundary.reflexField (.adjoint)) (basePrime p hp) = X.genericObject from
    boundaryOfGeneric_genericShimuraVariety_base p hp X.genericObject
      X.genericObject_testClass G H Y]
  exact ⟨Iso.refl _, X.isICM_of_smooth hsm⟩

end ModularPrimeToPICM

/-! ## 4. The legacy carrier: the full object plus Mathlib smoothness -/

/-- **The modular prime-to-`p` object together with the legacy smoothness
strengthening.**

`ICMGeometry.IsIntegralCanonicalModel` — and hence
`ModelGeometryBoundary.IsIntegralCanonicalModel` and the field
`CorrectedPreabelianTransferData.baseModel_isICM` — contains Mathlib's `Smooth`
for the model itself.  [Va3, 3.2.3 2)] asserts smoothness of the finite
quotients `𝓜/H^p`, not of their projective limit, so this is a strengthening of
the source, inherited from the legacy transfer carrier and *not* supplied by
Va3.

It is isolated here, in a separate structure, so that `ModularPrimeToPICM` — the
source-faithful full object — is free of it, and so that every use of the legacy
strengthening is visible in a type. -/
structure ModularSmoothPrimeToPICM (p : ℕ) (hp : p.Prime) extends ModularPrimeToPICM p hp where
  /-- The legacy Mathlib smoothness of the **full** model, required by
  `ICMGeometry.IsIntegralCanonicalModel` and not by [Va3, 3.2.3 2)]. -/
  model_smooth : Smooth toModularPrimeToPICM.model.structureMorphism

end StandardModularHeckePrimeToPModel
end VasiuICM
