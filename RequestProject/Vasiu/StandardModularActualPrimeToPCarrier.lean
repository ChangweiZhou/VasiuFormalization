import RequestProject.Vasiu.StandardModularPrimeToPCompactOpenLevels
import RequestProject.Vasiu.StandardModularPrimeToPGenericWiring
import RequestProject.Vasiu.StandardModularLevelThreeNoExtensionProperty
import RequestProject.Vasiu.StandardModularVa3AmbientPair

/-!
# K-CERT: the actual modular prime-to-`p` carrier

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): the full object `𝓜` over `Spec O_(v)` with
  its continuous `G^ad(𝔸_f^p)`-action and its generic identification.
* `Va3_src/Va3_2003.tex`, 3.2.3 2): the compact-open quotients `𝓜/H^p` below a
  base level `H₀`, smooth of finite type with finite étale transitions, and `𝓜`
  as their projective limit / pro-étale cover.
* `Va3_src/Va3_2003.tex`, 3.2.3 3): the extension property.
* `Va3_src/Va3_2003.tex`, §2.1: the ambient prime-to-`p` group is a locally
  compact totally disconnected topological group.

## What this module does (K-CERT, Parts B–F)

`StandardModularHeckePrimeToPModel.ModularPrimeToPICM` was, until now, only ever
a **caller argument**: every production endpoint took an opaque
`X : ModularPrimeToPICM p hp`, so nothing pinned its group levels to the actual
modular ones.  This module replaces that argument by a carrier built from the
actual modular data of the production index:

* the three clauses of [Va3, §2.1] are supplied by
  `StandardModularPrimeToPCompactOpenLevels` (theorems, not caller fields);
* the base level and the level-three level are the **actual principal
  prime-to-`p` level** `K(3)^p` of the production index
  (`modularPrimeToPPrincipalLevel p hp 3`), and the finer level is the actual
  principal level `K(N)^p` of an actual finer level index `3 ∣ N`;
* `fineLevel_le` and `levelThree_le` are the actual inclusions of those actual
  levels (`modularPrimeToPPrincipalLevel_antitone`, `le_rfl`);
* everything that [Va3] *derives* stays derived: the extension property of the
  full object (Part C) is `ModularPrimeToPICM.model_extensionProperty`, i.e.
  `ProEtaleEP.hasExtensionProperty_of_levelwise` applied to the projective-limit
  and level-wise clauses, never a field; the finite-level geometry (Part D) and
  the anti-vacuity statements (Part E) are the existing theorems, instantiated
  at the actual carrier.

`ActualModularPrimeToPSource` collects **exactly** the residual source clauses —
the ones the Part A audit (`K_CERT_PART_A_FIELD_AUDIT.md`) classifies as genuine
remaining theorems about the pro-object `𝓜` itself.  It is *not* a second
carrier: its level data is fixed to the actual modular levels, and
`actualModularPrimeToPICM_unbundled` lists the same clauses as individual
arguments, so that the residual of K-CERT is visible one clause at a time.

## The obstruction that makes this the honest reduction

`levelThree_proj_not_isIso` proves that for **any** `ModularPrimeToPICM` the
compact-open projection `𝓜 ⟶ 𝓜/H^p(3)` is not an isomorphism: otherwise the
extension property of `𝓜` (a theorem of the structure) would transport to the
integral fine level-three model, which
`StandardModularLevelThreeNoExtensionProperty.not_hasExtensionProperty_modularIntegralLevelThreeModel`
refutes.  So the carrier can never be obtained by truncating the tower at a
finite level, and in particular not from `modularIntegralLevelThreeModel`; the
residual clauses below are genuinely about the pro-object.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularActualPrimeToPCarrier

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularIntegralLevelThreeProduction
open StandardModularHeckePrimeToPModel
open StandardModularPrimeToPCompactOpenLevels

variable {p : ℕ} {hp : p.Prime}

/-! ## 0. The actual production levels -/

/-- **The actual base level `H₀` of the modular production** ([Va3, 3.2.3 2)]):
the actual principal prime-to-`p` level `K(3)^p` of `G^ad(𝔸_f^p)` at the actual
production index. -/
def actualBaseLevel (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    CompactOpenSubgroup (primeToPGroup p hp) :=
  modularPrimeToPPrincipalLevel p hp (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- **The actual level-three level `H^p(3)`**: the same actual principal level
`K(3)^p`, at which the production's distinguished compact-open quotient
`𝓜/H^p(3)` is the integral fine level-three model. -/
def actualLevelThree (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    CompactOpenSubgroup (primeToPGroup p hp) :=
  modularPrimeToPPrincipalLevel p hp (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- **The actual finer level `H^p_fine`**: the actual principal prime-to-`p`
level `K(N)^p` of an actual finer level index `N` with `3 ∣ N`. -/
def actualFineLevel (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    CompactOpenSubgroup (primeToPGroup p hp) :=
  modularPrimeToPPrincipalLevel p hp c

/-- The actual finer level is contained in the actual level-three level, by
antitonicity of the actual principal levels in the level index. -/
theorem actualFineLevel_le (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p)
    (c : ModularPrincipalLevelIndex p) (hc : 3 ∣ c.1) :
    (actualFineLevel p hp c).toSubgroup ≤ (actualLevelThree p hp five_le_p).toSubgroup :=
  modularPrimeToPPrincipalLevel_antitone p hp
    (c := ModularPrincipalLevelIndex.three p hp five_le_p) (d := c) hc

/-! ## 1. The residual source clauses -/

/-- **The residual source data of K-CERT.**

Every field is one of the clauses which the Part A audit classifies as a genuine
remaining theorem about the **pro-object** `𝓜` of [Va3, 3.2.3]; the group, its
topology, the three production levels and the two inclusion clauses are *not*
fields here — they are the actual modular data fixed above.

The fields are, in order: the full model and its action ([Va3, 3.2.3 1)]); the
compact-open quotient system with its universal property, its smooth finite-type
tower below `K(3)^p` and the projective-limit clause ([Va3, 3.2.3 2)]); surjectivity
onto `Spec O_(v)` ([Va3, 3.2.3 1)]); the level-wise extension
clause at the smooth test class (the smooth-test-class consequence of
[Va3, 3.2.3 3)], Néron–Ogg–Šafarevič at full prime-to-`p` level); the
identification of `𝓜/H^p(3)` with the actual integral fine level-three model;
and the anti-vacuity witness.

The pro-étale clause of [Va3, 3.2.3 2)] and the flatness half of [Va3, 3.2.3 1)] are
**not** fields: they are theorems of the tower and limit clauses
(`isProEtaleAtBaseLevel`, `model_flat` below; 2026-09-24). -/
structure ActualModularPrimeToPSource (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p)
    (fineIndex : ModularPrincipalLevelIndex p) (three_dvd_fineIndex : 3 ∣ fineIndex.1) where
  /-- [Va3, 3.2.3 1)]: the full integral model `𝓜` over `Spec O_(v)`. -/
  model : IntegralModelScheme (basePrime p hp).localRing
  /-- [Va3, 3.2.3 1)]: the `G^ad(𝔸_f^p)`-action on `𝓜` by `O_(v)`-automorphisms. -/
  action : HeckeAction (primeToPGroup p hp) model.structureMorphism
  /-- [Va3, 3.2.3 2)]: the compact-open quotients `𝓜/H^p` with their universal
  property, one for each compact open prime-to-`p` level. -/
  levels : FiniteLevelSystem action
  /-- [Va3, 3.2.3 2)]: below `K(3)^p` the quotients are smooth of finite type
  and the transitions are finite étale surjective. -/
  isSmoothTower : IsSmoothLevelTower levels (actualBaseLevel p hp five_le_p)
  /-- [Va3, 3.2.3 1)]: `𝓜` is surjective onto `Spec O_(v)`. -/
  model_surjective : Surjective model.structureMorphism
  /-- [Va3, 3.2.3 2)]: `𝓜 = lim_{H^p} 𝓜/H^p`, as a universal property. -/
  isLimitOfLevels : ∀ ⦃Z : Scheme.{0}⦄
      (g : ∀ H : CompactOpenSubgroup (primeToPGroup p hp), Z ⟶ (levels H).Q),
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup (primeToPGroup p hp)⦄
        (h : H₁.toSubgroup ≤ H₂.toSubgroup), g H₁ ≫ levels.transition h = g H₂) →
    ∃! v : Z ⟶ model.carrier, ∀ H, v ≫ (levels H).proj = g H
  /-- The level-wise extension clause at the **smooth test class**: the smooth-test-class
  consequence of [Va3, 3.2.3 3)] (via
  `hasExtensionProperty_smoothTestClass_of_hasExtensionProperty`), the only classical
  input of the extension property of the full object. -/
  levelwiseExtension : ∀ ⦃Y : Scheme.{0}⦄
      (fY : Y ⟶ ICMGeometry.baseScheme (basePrime p hp).localRing),
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass
      (basePrime p hp).localRing).IsHealthyRegular fY →
    ∀ u : ICMGeometry.genericFibre fY ⟶ ICMGeometry.genericFibre model.structureMorphism,
      u ≫ ICMGeometry.genericFibreStruct model.structureMorphism =
        ICMGeometry.genericFibreStruct fY →
      ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
        ∃! v : {v : Y ⟶ (levels H).Q // v ≫ (levels H).structMor = fY},
          ICMGeometry.genericFibreMap v.1 v.2 =
            u ≫ ICMGeometry.genericFibreMap (levels H).proj (levels H).proj_structMor
  /-- The production index: `𝓜/K(3)^p` is the actual integral fine level-three
  modular model. -/
  levelThreeIso : (levels (actualLevelThree p hp five_le_p)).Q ≅
    (modularIntegralLevelThreeModel p hp).carrier
  /-- That identification is one of `O_(v)`-schemes. -/
  levelThreeIso_over : levelThreeIso.hom ≫
      (modularIntegralLevelThreeModel p hp).structureMorphism =
    (levels (actualLevelThree p hp five_le_p)).structMor
  /-- Anti-vacuity: an actual element of `K(3)^p`. -/
  witness : primeToPGroup p hp
  /-- It lies in the actual level-three level. -/
  witness_mem : witness ∈ (actualLevelThree p hp five_le_p).toSubgroup
  /-- It actually moves the projection to `𝓜/K(N)^p`: the prime-to-`p` action is
  nontrivial at the finer actual level. -/
  witness_moves : (action witness).toHom ≫ (levels (actualFineLevel p hp fineIndex)).proj ≠
    (levels (actualFineLevel p hp fineIndex)).proj

namespace ActualModularPrimeToPSource

variable {five_le_p : 5 ≤ p} {fineIndex : ModularPrincipalLevelIndex p}
  {hfine : 3 ∣ fineIndex.1}

/-- **K-CERT: the actual modular prime-to-`p` integral canonical model.**

The carrier of [Va3, 3.2.3] at the actual modular production index.  Its group
is the actual prime-to-`p` point group `G^ad(𝔸_f^p)`, its three clauses of
[Va3, §2.1] are theorems, its base level and level-three level are the actual
principal level `K(3)^p`, its finer level is the actual principal level
`K(N)^p`, and its two inclusion clauses are the actual antitonicity of those
levels.  Only the pro-object clauses come from `S`. -/
def carrier (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    ModularPrimeToPICM p hp where
  topGroup := primeToPGroup_isTopologicalGroup p hp
  locallyCompact := primeToPGroup_locallyCompact p hp five_le_p
  totallyDisconnected := primeToPGroup_totallyDisconnected p hp
  model := S.model
  action := S.action
  levels := S.levels
  baseLevel := actualBaseLevel p hp five_le_p
  isSmoothTower := S.isSmoothTower
  model_surjective := S.model_surjective
  isLimitOfLevels := fun ⦃_Z⦄ g hg => S.isLimitOfLevels g hg
  levelwiseExtension := fun ⦃_Y⦄ fY hY u hu H => S.levelwiseExtension fY hY u hu H
  levelThree := actualLevelThree p hp five_le_p
  levelThree_le := le_rfl
  levelThreeIso := S.levelThreeIso
  levelThreeIso_over := S.levelThreeIso_over
  fineLevel := actualFineLevel p hp fineIndex
  fineLevel_le := actualFineLevel_le p hp five_le_p fineIndex hfine
  witness := S.witness
  witness_mem := S.witness_mem
  witness_moves := S.witness_moves

@[simp] theorem carrier_model (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.carrier.model = S.model := rfl

/-- **[Va3, 3.2.3 2)], pro-étale formulation**, as a theorem of the tower and limit
clauses (`ModularPrimeToPICM.isProEtaleAtBaseLevel'`). -/
theorem isProEtaleAtBaseLevel (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    ProEtale.IsVasiuProEtaleCover (S.levels (actualBaseLevel p hp five_le_p)).proj :=
  S.carrier.isProEtaleAtBaseLevel'

/-- **[Va3, 3.2.3 1)]: `𝓜` is flat over `Spec O_(v)`**, as a theorem
(`ModularPrimeToPICM.model_flat`). -/
theorem model_flat (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    Flat S.model.structureMorphism :=
  S.carrier.model_flat

@[simp] theorem carrier_baseLevel
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.carrier.baseLevel = actualBaseLevel p hp five_le_p := rfl

@[simp] theorem carrier_levelThree
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.carrier.levelThree = actualLevelThree p hp five_le_p := rfl

@[simp] theorem carrier_fineLevel
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.carrier.fineLevel = actualFineLevel p hp fineIndex := rfl

/-! ## 2. Part C — the extension property of the full object is derived -/

/-- **Part C: the smooth-test-class restriction of [Va3, 3.2.3 3)] for the
actual modular carrier, as a theorem.**

The extension property of the full object is *not* a field of
`ActualModularPrimeToPSource`: it is `ModularPrimeToPICM.model_extensionProperty`,
i.e. `ProEtaleEP.hasExtensionProperty_of_levelwise` applied to the
projective-limit clause `isLimitOfLevels` and the level-wise clause
`levelwiseExtension`, which are exactly the two clauses stored in the source
datum. -/
theorem model_extensionProperty
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
      S.model.structureMorphism :=
  S.carrier.model_extensionProperty

/-! ## 3. Part D — finite-level geometry below the base level -/

/-- **Part D: every compact open level below `K(3)^p` carries the source's
finite-type geometry** ([Va3, 3.2.3 2)]): the quotient `𝓜/H^p` is smooth,
locally of finite type, quasi-compact and surjective over `Spec O_(v)`.  None of
this is claimed of the full object. -/
theorem finiteLevelGeometry (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine)
    {H : CompactOpenSubgroup (primeToPGroup p hp)}
    (h : H.toSubgroup ≤ (actualBaseLevel p hp five_le_p).toSubgroup) :
    Smooth (S.levels H).structMor ∧ LocallyOfFiniteType (S.levels H).structMor ∧
      QuasiCompact (S.levels H).structMor ∧ Surjective (S.levels H).structMor :=
  S.carrier.finiteLevelGeometry h

/-- **Part D: the quotient universal property** of each compact-open member,
carried by the source's level system. -/
theorem isQuotient (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine)
    (H : CompactOpenSubgroup (primeToPGroup p hp)) :
    IsFiniteLevelQuotient S.action H.toSubgroup (S.levels H).proj :=
  (S.levels H).isQuotient

/-- **Part D: the transitions below the base level are finite étale
surjective** ([Va3, 3.2.3 2)]). -/
theorem transition_finiteEtale (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine)
    {H₁ H₂ : CompactOpenSubgroup (primeToPGroup p hp)} (h : H₁.toSubgroup ≤ H₂.toSubgroup)
    (h₂ : H₂.toSubgroup ≤ (actualBaseLevel p hp five_le_p).toSubgroup) :
    Etale (S.levels.transition h) ∧ IsFinite (S.levels.transition h) ∧
      Surjective (S.levels.transition h) :=
  S.carrier.transition_etale h h₂

/-- **Part D: the finite levels are admissible healthy regular test schemes**
([Va3, 3.2.2 1)], [Pur, Prop. 4.1]).  This is *not* the extension property of a finite
level, which is refuted at the level-three level. -/
theorem level_isHealthyRegular (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine)
    {H : CompactOpenSubgroup (primeToPGroup p hp)}
    (h : H.toSubgroup ≤ (actualBaseLevel p hp five_le_p).toSubgroup) :
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass
      ((basePrime p hp).localRing)).IsHealthyRegular (S.levels H).structMor :=
  S.carrier.level_isHealthyRegular h

/-! ## 4. Part E — anti-vacuity of the actual carrier -/

/-- **Part E, clause 1**: the actual finer level is *strictly* below the actual
level-three level, the witness lying in the second but not the first. -/
theorem fineLevel_lt_levelThree
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    (actualFineLevel p hp fineIndex).toSubgroup <
      (actualLevelThree p hp five_le_p).toSubgroup :=
  S.carrier.fineLevel_lt_levelThree

/-- **Part E, clause 2**: the witness moves the projection to the finer actual
quotient — this is the field `witness_moves`, recorded at the carrier. -/
theorem witness_moves' (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    (S.action S.witness).toHom ≫ (S.levels (actualFineLevel p hp fineIndex)).proj ≠
      (S.levels (actualFineLevel p hp fineIndex)).proj :=
  S.witness_moves

/-- **Part E, clause 3**: the transition `𝓜/K(N)^p ⟶ 𝓜/K(3)^p` between the two
actual principal levels is **not** an isomorphism. -/
theorem transition_fineLevel_not_isIso
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    ¬ IsIso (S.levels.transition
      (actualFineLevel_le p hp five_le_p fineIndex hfine)) :=
  S.carrier.transition_fineLevel_not_isIso

/-- **Part E, clause 4**: the full prime-to-`p` action is nontrivial — the
witness acts by an automorphism of `𝓜` different from the identity. -/
theorem action_witness_ne_one
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.action S.witness ≠ 1 :=
  S.carrier.witness_action_ne_one

/-- **Part E: the derived compact-open tower of the actual carrier is
nonconstant.** -/
theorem baseTower_isNonconstant
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.carrier.baseTower.IsNonconstant :=
  S.carrier.baseTower_isNonconstant

/-! ## 5. Part B — generic identification at the exact production index -/

/-- **Part B: the generic fibre of the actual level-three quotient is the actual
Hodge-cover generic object of the exact production package.**

This is `StandardModularPrimeToPGenericWiring.levelThreeQuotientGenericIso` at
the actual carrier; the generic semantics come from the exact generic package,
not from the level-blind boundary `ModularPrimeToPICM.heckeBoundary`. -/
def levelThreeQuotientGenericIso
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    ICMGeometry.genericFibre (S.levels (actualLevelThree p hp five_le_p)).structMor ≅
      (StandardModularExactGenericObjects.coverGenericObject p hp).carrier :=
  StandardModularPrimeToPGenericWiring.levelThreeQuotientGenericIso S.carrier

/-- **Part B: the generic object of the full actual model maps onto the actual
Hodge-cover generic Shimura object** (the level-three degeneracy map). -/
def fullToCoverGenericHom
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.carrier.genericObject.carrier ⟶
      (StandardModularExactGenericObjects.coverGenericObject p hp).carrier :=
  StandardModularPrimeToPGenericWiring.fullToCoverGenericHom S.carrier

/-- **Part B: it is a morphism of `ℚ`-schemes over the modular arithmetic
generic base.** -/
theorem fullToCoverGenericHom_over
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.fullToCoverGenericHom ≫
        (StandardModularExactGenericObjects.coverGenericObject p hp).structureMorphism =
      S.carrier.genericObject.structureMorphism :=
  StandardModularPrimeToPGenericWiring.fullToCoverGenericHom_over S.carrier

/-- **Part B: the actual adjoint generic object of the exact package receives
the generic object of the actual full model.** -/
def fullToAdjointGenericHom
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.carrier.genericObject.carrier ⟶
      (StandardModularAdjointGenericObject.adjointGenericObject p hp).carrier :=
  StandardModularPrimeToPGenericWiring.fullToAdjointGenericHom S.carrier

theorem fullToAdjointGenericHom_over
    (S : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine) :
    S.fullToAdjointGenericHom ≫
        (StandardModularAdjointGenericObject.adjointGenericObject p hp).structureMorphism =
      S.carrier.genericObject.structureMorphism :=
  StandardModularPrimeToPGenericWiring.fullToAdjointGenericHom_over S.carrier

end ActualModularPrimeToPSource

/-- **K-CERT: the actual modular prime-to-`p` carrier, with its residual source
clauses listed individually.**

This is `ActualModularPrimeToPSource.carrier` with the source datum unbundled:
the arguments of this definition are exactly the clauses of
[Va3, 3.2.3 1), 2), 3)] which remain to be proved for the modular pro-object
`𝓜`.  Everything else — the acting group `G^ad(𝔸_f^p)`, its three clauses of
[Va3, §2.1], the base level `K(3)^p`, the level-three level `K(3)^p`, the finer
level `K(N)^p` and the two inclusion clauses — is actual modular data of the
production index and is *not* an argument. -/
def actualModularPrimeToPICM (five_le_p : 5 ≤ p)
    (fineIndex : ModularPrincipalLevelIndex p) (three_dvd_fineIndex : 3 ∣ fineIndex.1)
    (model : IntegralModelScheme (basePrime p hp).localRing)
    (action : HeckeAction (primeToPGroup p hp) model.structureMorphism)
    (levels : FiniteLevelSystem action)
    (isSmoothTower : IsSmoothLevelTower levels (actualBaseLevel p hp five_le_p))
    (model_surjective : Surjective model.structureMorphism)
    (isLimitOfLevels : ∀ ⦃Z : Scheme.{0}⦄
        (g : ∀ H : CompactOpenSubgroup (primeToPGroup p hp), Z ⟶ (levels H).Q),
      (∀ ⦃H₁ H₂ : CompactOpenSubgroup (primeToPGroup p hp)⦄
          (h : H₁.toSubgroup ≤ H₂.toSubgroup), g H₁ ≫ levels.transition h = g H₂) →
      ∃! v : Z ⟶ model.carrier, ∀ H, v ≫ (levels H).proj = g H)
    (levelwiseExtension : ∀ ⦃Y : Scheme.{0}⦄
        (fY : Y ⟶ ICMGeometry.baseScheme (basePrime p hp).localRing),
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass
        (basePrime p hp).localRing).IsHealthyRegular fY →
      ∀ u : ICMGeometry.genericFibre fY ⟶ ICMGeometry.genericFibre model.structureMorphism,
        u ≫ ICMGeometry.genericFibreStruct model.structureMorphism =
          ICMGeometry.genericFibreStruct fY →
        ∀ H : CompactOpenSubgroup (primeToPGroup p hp),
          ∃! v : {v : Y ⟶ (levels H).Q // v ≫ (levels H).structMor = fY},
            ICMGeometry.genericFibreMap v.1 v.2 =
              u ≫ ICMGeometry.genericFibreMap (levels H).proj (levels H).proj_structMor)
    (levelThreeIso : (levels (actualLevelThree p hp five_le_p)).Q ≅
      (modularIntegralLevelThreeModel p hp).carrier)
    (levelThreeIso_over : levelThreeIso.hom ≫
        (modularIntegralLevelThreeModel p hp).structureMorphism =
      (levels (actualLevelThree p hp five_le_p)).structMor)
    (witness : primeToPGroup p hp)
    (witness_mem : witness ∈ (actualLevelThree p hp five_le_p).toSubgroup)
    (witness_moves : (action witness).toHom ≫ (levels (actualFineLevel p hp fineIndex)).proj ≠
      (levels (actualFineLevel p hp fineIndex)).proj) :
    ModularPrimeToPICM p hp :=
  ActualModularPrimeToPSource.carrier
    { model, action, levels, isSmoothTower, model_surjective,
      isLimitOfLevels, levelwiseExtension, levelThreeIso, levelThreeIso_over, witness,
      witness_mem, witness_moves :
      ActualModularPrimeToPSource p hp five_le_p fineIndex three_dvd_fineIndex }


/-! ## 6. The obstruction: no finite-level truncation is a carrier -/

/-- **No `ModularPrimeToPICM` is a finite-level truncation at level three.**

If the compact-open projection `𝓜 ⟶ 𝓜/H^p(3)` were an isomorphism, then
composing with `levelThreeIso` would identify `𝓜` with the integral fine
level-three model over `Spec O_(v)`, and the extension property of `𝓜` — a
*theorem* of the structure, by pro-étale descent — would transport to that
finite-level model by `ICMGeometry.hasExtensionProperty_of_iso`.  That is
refuted by
`StandardModularLevelThreeNoExtensionProperty.not_hasExtensionProperty_modularIntegralLevelThreeModel`.

So the pro-object clauses of `ActualModularPrimeToPSource` cannot be satisfied
by any truncated tower, and in particular not by `modularIntegralLevelThreeModel`
itself. -/
theorem levelThree_proj_not_isIso (X : ModularPrimeToPICM p hp) (five_le_p : 5 ≤ p) :
    ¬ IsIso (X.levels X.levelThree).proj := by
  intro hiso
  haveI := hiso
  have hφ : (asIso (X.levels X.levelThree).proj ≪≫ X.levelThreeIso).hom ≫
      (modularIntegralLevelThreeModel p hp).structureMorphism =
        X.model.structureMorphism := by
    simp only [Iso.trans_hom, asIso_hom, Category.assoc, X.levelThreeIso_over]
    exact (X.levels X.levelThree).proj_structMor
  exact StandardModularLevelThreeNoExtensionProperty.not_hasExtensionProperty_modularIntegralLevelThreeModel
    p hp five_le_p _ (ICMGeometry.hasExtensionProperty_of_iso _ hφ X.model_extensionProperty)

end StandardModularActualPrimeToPCarrier
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularPrimeToPCompactOpenLevels.primeToPGroup_isTopologicalGroup
#print axioms VasiuICM.StandardModularPrimeToPCompactOpenLevels.primeToPGroup_locallyCompact
#print axioms VasiuICM.StandardModularPrimeToPCompactOpenLevels.primeToPGroup_totallyDisconnected
#print axioms
  VasiuICM.StandardModularPrimeToPCompactOpenLevels.modularPrimeToPPrincipalLevel_antitone
#print axioms VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.carrier
#print axioms VasiuICM.StandardModularActualPrimeToPCarrier.actualModularPrimeToPICM
#print axioms
  VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.model_extensionProperty
#print axioms
  VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.finiteLevelGeometry
#print axioms
  VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.transition_fineLevel_not_isIso
#print axioms
  VasiuICM.StandardModularActualPrimeToPCarrier.ActualModularPrimeToPSource.baseTower_isNonconstant
#print axioms VasiuICM.StandardModularActualPrimeToPCarrier.levelThree_proj_not_isIso
