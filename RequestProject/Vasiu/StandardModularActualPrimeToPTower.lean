import RequestProject.Vasiu.StandardModularActualPrimeToPCarrier
import RequestProject.Conditional.CofinalLevelLimit
import RequestProject.Vasiu.StandardModularPrincipalCongruenceBasis

/-!
# K-CERT rescue round: faithful flatness as a theorem, and the principal-level route to the limit

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1): `𝓜` is a **faithfully flat** `O_(v)`-scheme.
* `Va3_src/Va3_2003.tex`, 3.2.3 2): the compact-open quotients, the finite étale
  tower below the base level, and `𝓜 = lim_{H^p} 𝓜/H^p`.

## What this module removes from the K-CERT residual

The previous round exposed twelve residual clauses for the actual modular
prime-to-`p` carrier (`K_CERT_ROUND_REPORT.md`).  Two of them —
`model_surjective` and `model_flat`, i.e. the faithful flatness of
[Va3, 3.2.3 1)] — are **not independent**: they follow from the pro-étale
clause at the base level together with the geometry of the actual integral fine
level-three model, because

`𝓜 ⟶ Spec O_(v)` factors as `𝓜 ⟶ 𝓜/K(3)^p ⟶ Spec O_(v)`,

the first morphism being flat and surjective as a Vasiu pro-étale cover and the
second being (via the production's `levelThreeIso`) the smooth surjective
structure morphism of `modularIntegralLevelThreeModel`.  They are proved here as
`ActualModularPrimeToPTowerSource.model_flat` and `.model_surjective`, and the
residual source datum `ActualModularPrimeToPTowerSource` no longer carries them:
its clauses are exactly the previous twelve minus these two.

**2026-09-24.** The pro-étale clause at the base level is not independent either: it
is a theorem of the smooth tower and the projective-limit clause
(`FiniteLevel.isVasiuProEtaleCover_proj`: the limit of a tower with finite transitions
is flat and surjective over each level).  It is no longer a field; the residual datum
has nine clauses, and `isProEtaleAtBaseLevel` below is a theorem.

The module also supplies the **principal-level route** to the projective-limit
clause:

* `principalLevelsCofinal` proves that every compact open level of
  `G^ad(𝔸_f^p)` contains a principal level `K(N)^p`, using the proved
  neighborhood basis of the actual principal congruence subgroups;
* `isLimitOfLevels_of_principal` — the projective-limit clause
  over the **principal** levels `K(N)^p` implies the clause over *all* compact
  open levels, which is the shape the carrier needs.  So a construction of the
  tower only has to produce the limit property along the principal congruence
  tower, as in the source.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularActualPrimeToPTower

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularIntegralLevelThreeProduction
open StandardModularHeckePrimeToPModel
open StandardModularPrimeToPCompactOpenLevels
open StandardModularActualPrimeToPCarrier

variable {p : ℕ} {hp : p.Prime}

/-! ## 1. Part D — cofinality of the principal prime-to-`p` levels -/

/-- **Part D, the isolated cofinality statement**: the principal prime-to-`p`
levels `K(N)^p` are cofinal among the compact open subgroups of `G^ad(𝔸_f^p)`,
i.e. they form a fundamental system of neighbourhoods of the identity.

This property is proved below as `principalLevelsCofinal`; it is no longer a
caller input to the principal-level limit theorem. -/
def PrincipalLevelsCofinal (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ H : CompactOpenSubgroup (primeToPGroup p hp), ∃ c : ModularPrincipalLevelIndex p,
    (modularPrimeToPPrincipalLevel p hp c).toSubgroup ≤ H.toSubgroup

/-- Every compact open subgroup contains an actual principal congruence level. -/
theorem principalLevelsCofinal (p : ℕ) (hp : p.Prime) :
    PrincipalLevelsCofinal p hp := by
  intro H
  exact StandardModularPrincipalCongruenceBasis.principalLevelsNhdsBasis p hp
    (H.toSubgroup : Set (primeToPGroup p hp)) (H.isOpen'.mem_nhds H.toSubgroup.one_mem)

/-- Cofinality of the principal levels, in the form consumed by the general
cofinal-limit theorem. -/
theorem isCofinalLevelIndex_of_principalLevelsCofinal (h : PrincipalLevelsCofinal p hp) :
    IsCofinalLevelIndex (modularPrimeToPPrincipalLevel p hp) := h

/-- **Part D + Part F: the projective-limit clause needs only the principal
levels.**

Since the principal levels `K(N)^p` are cofinal, a level system which is the
projective limit of its principal members is the projective limit of *all* its
compact-open members — which is exactly the `isLimitOfLevels` clause of
[Va3, 3.2.3 2)] required by `ModularPrimeToPICM`.

So the construction of the modular tower only has to exhibit the limit along the
principal congruence tower, as the source does. -/
theorem isLimitOfLevels_of_principal
    {M : Scheme.{0}} {f : M ⟶ ICMGeometry.baseScheme (basePrime p hp).localRing}
    {ρ : HeckeAction (primeToPGroup p hp) f} (D : FiniteLevelSystem ρ)
    (hlim : ∀ ⦃Z : Scheme.{0}⦄ (g : ∀ c : ModularPrincipalLevelIndex p,
        Z ⟶ (D (modularPrimeToPPrincipalLevel p hp c)).Q),
      (∀ (c d : ModularPrincipalLevelIndex p)
          (h : (modularPrimeToPPrincipalLevel p hp c).toSubgroup ≤
            (modularPrimeToPPrincipalLevel p hp d).toSubgroup),
        g c ≫ D.transition h = g d) →
      ∃! v : Z ⟶ M, ∀ c, v ≫ (D (modularPrimeToPPrincipalLevel p hp c)).proj = g c) :
    ∀ ⦃Z : Scheme.{0}⦄ (g : ∀ H : CompactOpenSubgroup (primeToPGroup p hp), Z ⟶ (D H).Q),
      (∀ ⦃H₁ H₂ : CompactOpenSubgroup (primeToPGroup p hp)⦄
          (h : H₁.toSubgroup ≤ H₂.toSubgroup), g H₁ ≫ D.transition h = g H₂) →
      ∃! v : Z ⟶ M, ∀ H, v ≫ (D H).proj = g H :=
  D.isLimitOfLevels_of_cofinal (modularPrimeToPPrincipalLevel p hp)
    (principalLevelsCofinal p hp) hlim

/-! ## 2. Part G — faithful flatness of the full object is a theorem -/

/-- **The residual source datum of K-CERT after the rescue round.**

Exactly the clauses of the previous round's `ActualModularPrimeToPSource`
**minus** `model_surjective`, `model_flat` and the pro-étale clause, which are now
theorems (`model_flat`, `model_surjective`, `isProEtaleAtBaseLevel` below).  Everything
else is unchanged and has the same type as the corresponding field of
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM`. -/
structure ActualModularPrimeToPTowerSource (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p)
    (fineIndex : ModularPrincipalLevelIndex p) (three_dvd_fineIndex : 3 ∣ fineIndex.1) where
  /-- [Va3, 3.2.3 1)]: the full integral model `𝓜` over `Spec O_(v)`. -/
  model : IntegralModelScheme (basePrime p hp).localRing
  /-- [Va3, 3.2.3 1)]: the `G^ad(𝔸_f^p)`-action on `𝓜`. -/
  action : HeckeAction (primeToPGroup p hp) model.structureMorphism
  /-- [Va3, 3.2.3 2)]: the compact-open quotients with their universal
  property. -/
  levels : FiniteLevelSystem action
  /-- [Va3, 3.2.3 2)]: the smooth finite-type tower with finite étale
  transitions below `K(3)^p`. -/
  isSmoothTower : IsSmoothLevelTower levels (actualBaseLevel p hp five_le_p)
  /-- [Va3, 3.2.3 2)]: `𝓜 = lim_{H^p} 𝓜/H^p`. -/
  isLimitOfLevels : ∀ ⦃Z : Scheme.{0}⦄
      (g : ∀ H : CompactOpenSubgroup (primeToPGroup p hp), Z ⟶ (levels H).Q),
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup (primeToPGroup p hp)⦄
        (h : H₁.toSubgroup ≤ H₂.toSubgroup), g H₁ ≫ levels.transition h = g H₂) →
    ∃! v : Z ⟶ model.carrier, ∀ H, v ≫ (levels H).proj = g H
  /-- The level-wise extension clause at the **smooth test class**: the
  smooth-test-class restriction of [Va3, 3.2.3 3)], which tests against the
  larger healthy-regular class. -/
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
  /-- It actually moves the projection to `𝓜/K(N)^p`. -/
  witness_moves : (action witness).toHom ≫ (levels (actualFineLevel p hp fineIndex)).proj ≠
    (levels (actualFineLevel p hp fineIndex)).proj

namespace ActualModularPrimeToPTowerSource

variable {five_le_p : 5 ≤ p} {fineIndex : ModularPrincipalLevelIndex p}
  {hfine : 3 ∣ fineIndex.1}

variable (S : ActualModularPrimeToPTowerSource p hp five_le_p fineIndex hfine)

/-- **[Va3, 3.2.3 2)]: `𝓜` is a pro-étale cover of `𝓜/K(3)^p`**, as a theorem of the
smooth tower and the projective-limit clause (`FiniteLevel.isVasiuProEtaleCover_proj`). -/
theorem isProEtaleAtBaseLevel :
    ProEtale.IsVasiuProEtaleCover (S.levels (actualBaseLevel p hp five_le_p)).proj := by
  haveI := primeToPGroup_isTopologicalGroup p hp
  exact FiniteLevel.isVasiuProEtaleCover_proj S.levels S.isSmoothTower
    (fun _ g hg => S.isLimitOfLevels g hg)

/-- The structure morphism of the actual level-three quotient is flat: through
`levelThreeIso` it is the structure morphism of the actual integral fine
level-three model, which is smooth over `Spec O_(v)`. -/
theorem levelThree_structMor_flat :
    Flat (S.levels (actualLevelThree p hp five_le_p)).structMor := by
  rw [← S.levelThreeIso_over]
  haveI : Smooth (modularIntegralLevelThreeModel p hp).structureMorphism :=
    modularIntegralLevelThreeModel_smooth p hp
  haveI : IsIso S.levelThreeIso.hom := inferInstance
  infer_instance

/-- The structure morphism of the actual level-three quotient is surjective:
through `levelThreeIso` it is the structure morphism of the actual integral fine
level-three model, which is surjective onto `Spec O_(v)`. -/
theorem levelThree_structMor_surjective :
    Surjective (S.levels (actualLevelThree p hp five_le_p)).structMor := by
  rw [← S.levelThreeIso_over]
  haveI : Surjective (modularIntegralLevelThreeModel p hp).structureMorphism :=
    modularIntegralLevelThreeModel_surjective p hp five_le_p
  haveI : IsIso S.levelThreeIso.hom := inferInstance
  infer_instance

/-- **Part G: `𝓜` is flat over `Spec O_(v)`** ([Va3, 3.2.3 1)]), as a theorem of
the tower rather than a source clause.

`𝓜 ⟶ Spec O_(v)` factors as the pro-étale cover `𝓜 ⟶ 𝓜/K(3)^p` (flat, being a
cofiltered limit of étale covers) followed by the structure morphism of the
integral fine level-three model (flat, being smooth). -/
theorem model_flat : Flat S.model.structureMorphism := by
  have hfac : (S.levels (actualLevelThree p hp five_le_p)).proj ≫
      (S.levels (actualLevelThree p hp five_le_p)).structMor = S.model.structureMorphism :=
    (S.levels _).proj_structMor
  rw [← hfac]
  haveI : Flat (S.levels (actualLevelThree p hp five_le_p)).proj :=
    S.isProEtaleAtBaseLevel.flat
  haveI := S.levelThree_structMor_flat
  infer_instance

/-- **Part G: `𝓜` is surjective onto `Spec O_(v)`** ([Va3, 3.2.3 1)]), as a
theorem: the pro-étale cover `𝓜 ⟶ 𝓜/K(3)^p` is surjective and so is the
structure morphism of the integral fine level-three model.

With `model_flat` this is the faithful flatness of [Va3, 3.2.3 1)]. -/
theorem model_surjective : Surjective S.model.structureMorphism := by
  have hfac : (S.levels (actualLevelThree p hp five_le_p)).proj ≫
      (S.levels (actualLevelThree p hp five_le_p)).structMor = S.model.structureMorphism :=
    (S.levels _).proj_structMor
  rw [← hfac]
  haveI : Surjective (S.levels (actualLevelThree p hp five_le_p)).proj :=
    S.isProEtaleAtBaseLevel.surjective
  haveI := S.levelThree_structMor_surjective
  infer_instance

/-- The reduced residual datum produces the datum of the previous round, surjectivity
being supplied by the theorem above. -/
def toSource : ActualModularPrimeToPSource p hp five_le_p fineIndex hfine where
  model := S.model
  action := S.action
  levels := S.levels
  isSmoothTower := S.isSmoothTower
  model_surjective := S.model_surjective
  isLimitOfLevels := fun ⦃_Z⦄ g hg => S.isLimitOfLevels g hg
  levelwiseExtension := fun ⦃_Y⦄ fY hY u hu H => S.levelwiseExtension fY hY u hu H
  levelThreeIso := S.levelThreeIso
  levelThreeIso_over := S.levelThreeIso_over
  witness := S.witness
  witness_mem := S.witness_mem
  witness_moves := S.witness_moves

/-- **The actual modular prime-to-`p` carrier from the reduced residual
datum.** -/
def carrier : ModularPrimeToPICM p hp := S.toSource.carrier

/-- The full extension property for the reduced datum at the smooth test class
(the smooth-test-class restriction of [Va3, 3.2.3 3)]): still a theorem, derived
from the projective-limit and level-wise clauses. -/
theorem model_extensionProperty :
    ICMGeometry.HasExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
      S.model.structureMorphism :=
  S.toSource.model_extensionProperty

end ActualModularPrimeToPTowerSource

/-- **K-CERT after the rescue round: the actual modular prime-to-`p` carrier
with its residual clauses listed individually.**

The arguments are the previous round's twelve residual clauses **minus**
`model_surjective`, `model_flat` and the pro-étale clause, which are now theorems of
the others. -/
def actualModularPrimeToPICM_ofTower (five_le_p : 5 ≤ p)
    (fineIndex : ModularPrincipalLevelIndex p) (three_dvd_fineIndex : 3 ∣ fineIndex.1)
    (model : IntegralModelScheme (basePrime p hp).localRing)
    (action : HeckeAction (primeToPGroup p hp) model.structureMorphism)
    (levels : FiniteLevelSystem action)
    (isSmoothTower : IsSmoothLevelTower levels (actualBaseLevel p hp five_le_p))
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
  ActualModularPrimeToPTowerSource.carrier
    { model, action, levels, isSmoothTower, isLimitOfLevels,
      levelwiseExtension, levelThreeIso, levelThreeIso_over, witness, witness_mem,
      witness_moves :
      ActualModularPrimeToPTowerSource p hp five_le_p fineIndex three_dvd_fineIndex }

end StandardModularActualPrimeToPTower
end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualPrimeToPTower.ActualModularPrimeToPTowerSource.model_flat
#print axioms
  VasiuICM.StandardModularActualPrimeToPTower.ActualModularPrimeToPTowerSource.model_surjective
#print axioms VasiuICM.StandardModularActualPrimeToPTower.isLimitOfLevels_of_principal
#print axioms VasiuICM.StandardModularActualPrimeToPTower.actualModularPrimeToPICM_ofTower
