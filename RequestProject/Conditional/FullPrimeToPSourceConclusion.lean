import RequestProject.Conditional.FullPrimeToPCanonicalModel
import RequestProject.Conditional.AllLevelCoverWithEP

/-!
# The full prime-to-`p` source conclusion, separated from the finite-level one

`ICMGeometry.IsFullPrimeToPCanonicalModel` records five clauses of [Va3, 3.2.3]:
flatness, surjectivity, quasi-compactness, the generic identification over the
base, and the extension property.  Those five are genuinely about the full
object, but they are **not** the whole of Vasiu's definition.

[Va3, 3.2.3 1)] additionally asks for a `G(𝔸_f^p)`-**continuous action** and for
the generic identification to be **equivariant**; [Va3, 3.2.3 2)] asks for a
compact open subgroup `H₀` below which the quotients `𝓜/H^p` are smooth of
finite type.  Neither clause is expressible in the five-field predicate, and
neither follows from it.

This module adds action, equivariance and finite-quotient data, so that a
full-object candidate and a finite-level conclusion have distinct types:

* `FullPrimeToPSourceConclusion` — the full-object conclusion: the five clauses
  **plus** the action, the equivariance of the generic identification, the
  compact-open quotient system, and the good base level with its smooth tower.
* `FullPrimeToPSourceConclusion.toCore` — the five-clause predicate is a
  projection of it, never a substitute for it.
* `FullPrimeToPSourceConclusion.smooth_quotient` — at a level below the base
  level the finite quotient is smooth of finite type.  This is where Mathlib's
  `Smooth` legitimately appears: on the **finite** quotients, not on the full
  object.

The full model is explicitly the inverse limit of its actual compact-open
quotients. Each sufficiently small quotient retains a finite-transition
pro-etale presentation of its projection from that same full model. These
clauses prevent an arbitrary EP cover from being substituted for the model.

The constructor below derives the full EP from the existing levelwise
extension theorem. Constructing the required tower and its geometric generic
identification for the intended Shimura datum remains a mathematical task;
this conditional interface is not an unconditional Target-M proof. The exact
Deligne-continuity interpretation and the intended healthy-regular test class
must likewise be certified at the actual Shimura objects.

It does not assert Mathlib
`Smooth` of `structureMorphism`; the repository has already shown that this is
the wrong notion at the infinite-level object.  It does not construct any
inhabitant.  It is an interface repair, and every field is a clause of the
source rather than a restatement of a missing theorem.

## Contents (no `sorry`, no new axioms)
-/

noncomputable section

namespace VasiuICM
namespace ICMGeometry

open CategoryTheory AlgebraicGeometry
open VasiuICM.FiniteLevel

universe u

variable {O : Type u} [CommRing O]

/-- Full-object data for the prime-to-`p` source conclusion.

The actual inverse-limit identification and finite-transition presentations
are retained separately from finite-level smoothness and full-model EP.
In particular the generic
object `generic` is supplied as an independent scheme with its own `K`-structure
morphism: it is *not* defined to be the generic fibre of `model`, which would
make the identification vacuous, and it is *not* a finite-level quotient. -/
structure FullPrimeToPSourceConclusion (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    (T : HealthyRegularTestClass O) where
  /-- [Va3, 3.2.3 1)]: the full prime-to-`p` integral model `𝓜`. -/
  model : Scheme.{u}
  /-- Its structure morphism to `Spec O_(v)`. -/
  structureMorphism : model ⟶ baseScheme O
  /-- [Va3, 3.2.3 1)]: the actual full generic object `Sh_H(G,X)`, given
  independently of `model`. -/
  generic : Scheme.{u}
  /-- Its structure morphism to `Spec L`. -/
  genericStruct : generic ⟶ genericBase O
  /-- [Va3, 3.2.3 1)]: the generic identification `𝓜_L ⥲ Sh_H(G,X)`. -/
  genericIso : genericFibre structureMorphism ≅ generic
  /-- Flatness, surjectivity, quasi-compactness, compatibility over `L`, and the
  extension property — the five clauses of `IsFullPrimeToPCanonicalModel`. -/
  core : IsFullPrimeToPCanonicalModel T structureMorphism genericStruct genericIso
  /-- [Va3, 3.2.3 1)]: the prime-to-`p` action on `𝓜` by `O`-automorphisms. -/
  action : HeckeAction Γ structureMorphism
  /-- [Va3, 3.2.3 1)]: the corresponding action on the generic object. -/
  genericAction : Γ →* AutOver genericStruct
  /-- [Va3, 3.2.3 1)]: **the generic identification is equivariant.**  This is
  the clause that a five-field predicate cannot state, and it is what makes the
  action on `𝓜` the action of the source rather than an arbitrary one. -/
  genericIso_equivariant : ∀ γ : Γ,
    genericFibreMap (action γ).toHom (AutOver.toHom_over (action γ)) ≫ genericIso.hom
      = genericIso.hom ≫ (genericAction γ).toHom
  /-- [Va3, 3.2.3 2)]: the compact-open quotient system `𝓜/H^p`. -/
  levels : FiniteLevelSystem action
  /-- [Va3, 3.2.3 2)]: the compact open subgroup `H₀` of the source. -/
  baseLevel : CompactOpenSubgroup Γ
  /-- [Va3, 3.2.3 2)]: below `H₀` the quotients are smooth of finite type and the
  transitions are finite étale surjective. -/
  smoothTower : IsSmoothLevelTower levels baseLevel
  /-- Actual presentations of the projections from this full model to its
  sufficiently small finite quotients, retaining finite transitions. -/
  levelPresentation : ∀ {H : CompactOpenSubgroup Γ},
    H.toSubgroup ≤ baseLevel.toSubgroup →
      ProEtale.FiniteTransitionProEtaleCoverData (levels H).proj
  /-- The actual full model is the inverse limit of its compact-open quotients.
  This is an equality of universal properties, not an identification with any
  single finite-level scheme. -/
  isLimitOfLevels : ∀ ⦃Z : Scheme.{u}⦄ (g : ∀ H : CompactOpenSubgroup Γ, Z ⟶ (levels H).Q),
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      g H₁ ≫ levels.transition h = g H₂) →
    ∃! v : Z ⟶ model, ∀ H, v ≫ (levels H).proj = g H

namespace FullPrimeToPSourceConclusion

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {T : HealthyRegularTestClass O}
variable (C : FullPrimeToPSourceConclusion Γ T)

/-- The five-clause predicate is a **projection** of the full conclusion. -/
theorem toCore :
    IsFullPrimeToPCanonicalModel T C.structureMorphism C.genericStruct C.genericIso :=
  C.core

/-- [Va3, 3.2.3 1)]: the full model is flat over `Spec O_(v)`. -/
theorem flat : Flat C.structureMorphism := C.core.flat

/-- [Va3, 3.2.3 1)]: the full model is surjective onto `Spec O_(v)`. -/
theorem surjective : Surjective C.structureMorphism := C.core.surjective

/-- [Va3, 3.2.3 2)] / [Va3, 6.2.3]: the full model is quasi-compact. -/
theorem quasiCompact : QuasiCompact C.structureMorphism := C.core.quasiCompact

/-- [Va3, 3.2.3 3)]: the full model has the extension property **for the test
class `T`**.  When `T` is `HealthyRegularTestClass.smoothTestClass` this is the
extension property against smooth test schemes only, which is a restriction of
the source's healthy-regular class, not the source clause itself. -/
theorem extensionProperty : HasExtensionProperty T C.structureMorphism :=
  C.core.extensionProperty

/-- **Where Mathlib `Smooth` legitimately appears: on the finite quotients.**

[Va3, 3.2.3 2)] expresses smoothness of the full object through its sufficiently
small finite quotients.  At a level `H` below the good base level, `𝓜/H^p` is
smooth, locally of finite type and quasi-compact over `Spec O_(v)` — i.e. smooth
of finite type.  Nothing here asserts `Smooth C.structureMorphism`, and the
repository's full/finite smoothness separation shows why that assertion would be
wrong at the infinite-level object. -/
theorem smooth_quotient {H : CompactOpenSubgroup Γ}
    (hH : H.toSubgroup ≤ C.baseLevel.toSubgroup) :
    Smooth (C.levels H).structMor :=
  C.smoothTower.smooth hH

/-- The finite quotient below the good base level is locally of finite type. -/
theorem locallyOfFiniteType_quotient {H : CompactOpenSubgroup Γ}
    (hH : H.toSubgroup ≤ C.baseLevel.toSubgroup) :
    LocallyOfFiniteType (C.levels H).structMor :=
  C.smoothTower.locallyOfFiniteType hH

/-- The finite quotient below the good base level is quasi-compact. -/
theorem quasiCompact_quotient {H : CompactOpenSubgroup Γ}
    (hH : H.toSubgroup ≤ C.baseLevel.toSubgroup) :
    QuasiCompact (C.levels H).structMor :=
  C.smoothTower.quasiCompact hH

/-- [Va3, 3.2.3 2)]: the transitions below the good base level are finite étale
surjective. -/
theorem transition_etale {H₁ H₂ : CompactOpenSubgroup Γ}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) (hH₂ : H₂.toSubgroup ≤ C.baseLevel.toSubgroup) :
    Etale (C.levels.transition h) :=
  C.smoothTower.etale h hH₂

/-- The all-level EP cover of a finite quotient uses exactly the full model
and exactly the actual level projection. No EP is asserted of the quotient. -/
def allLevelCover {H : CompactOpenSubgroup Γ}
    (hH : H.toSubgroup ≤ C.baseLevel.toSubgroup) :
    AllLevelCoverWithEP T (C.levels H).structMor where
  carrier := C.model
  proj := (C.levels H).proj
  projPresentation := C.levelPresentation hH
  extensionProperty := by
    rw [(C.levels H).proj_structMor]
    exact C.extensionProperty

/-- Every actual quotient is surjective over the base, by factorization of the
surjective full-model structure morphism. -/
theorem surjective_quotient (H : CompactOpenSubgroup Γ) :
    Surjective (C.levels H).structMor := by
  haveI : Surjective ((C.levels H).proj ≫ (C.levels H).structMor) := by
    rw [(C.levels H).proj_structMor]
    exact C.surjective
  exact Surjective.of_comp (f := (C.levels H).proj) _

/-- Construct the corrected full conclusion from a full tower and its exact
independent generic identification. EP is derived from levelwise extension;
no Mathlib smoothness of the full model or EP of a finite quotient occurs. -/
def ofFullPrimeToPICM {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
    (X : FullHeckeICM.FullPrimeToPICM Γ O T) (V : Scheme.{0})
    (v : V ⟶ genericBase O) (e : genericFibre X.modelStructure ≅ V)
    (he : e.hom ≫ v = genericFibreStruct X.modelStructure)
    (genericAction : Γ →* AutOver v)
    (equivariant : ∀ γ : Γ,
      genericFibreMap (X.action γ).toHom (AutOver.toHom_over (X.action γ)) ≫ e.hom =
        e.hom ≫ (genericAction γ).toHom)
    (presentations : ∀ {H : CompactOpenSubgroup Γ},
      H.toSubgroup ≤ X.baseLevel.toSubgroup →
        ProEtale.FiniteTransitionProEtaleCoverData (X.levels H).proj) :
    FullPrimeToPSourceConclusion Γ T where
  model := X.model
  structureMorphism := X.modelStructure
  generic := V
  genericStruct := v
  genericIso := e
  core := X.isFullPrimeToPCanonicalModel v e he
  action := X.action
  genericAction := genericAction
  genericIso_equivariant := equivariant
  levels := X.levels
  baseLevel := X.baseLevel
  smoothTower := X.isSmoothTower
  levelPresentation := presentations
  isLimitOfLevels := X.isLimitOfLevels

end FullPrimeToPSourceConclusion

end ICMGeometry
end VasiuICM

#print axioms VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion
#print axioms VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion.smooth_quotient
#print axioms VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion.extensionProperty

