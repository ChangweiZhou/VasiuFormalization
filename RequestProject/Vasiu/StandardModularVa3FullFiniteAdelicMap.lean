import RequestProject.Vasiu.StandardModularVa3FullCompactQuotient
import RequestProject.Vasiu.StandardModularVa3FiniteAdelicMap
import RequestProject.Vasiu.StandardModularAdjointPrimeToPLevel

/-!
# Va3 6.2.3's field `P` over the **full** finite-adelic group

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the compact open subgroup `𝒽₀ ⊆ 𝒽` and
  the finite-adelic homomorphism `G₂(𝔸_f^p) → G(𝔸_f^p)` induced by the map of
  Shimura pairs `(G₂,X₂) → (G,X)`, for which the generic Shimura morphism is
  equivariant.
* `Va3_src/Va3_2003.tex`, §2.4: functoriality of Shimura varieties along a map
  of Shimura pairs.
* `Va3_src/Va3_2003.tex`, §3.2.7(3): the target group `G₂ = GL₂ × 𝔾ₘ` and its
  map to the adjoint group `G = PGL₂`.

## What is repaired here

An earlier round built Va3 6.2.3's field `P` by *restricting the ambient group
to the toric factor* `𝔾ₘ(𝔸_f)`, which is contained in the kernel of
`G₂(𝔸_f) → G^{ad}(𝔸_f)` a priori
(`ActualModularProductionInput.toricFiniteAdelicMap_eq_one`).  That makes the
kernel clause `compactOpen_mem_ker` true for a degenerate reason, and it is
exactly the specialization this campaign rejects.

This module constructs the field over the **actual ambient group**
`G₂(𝔸_f) = ModularCurveToricTarget.group.Points 𝔸_f` and the **actual**
finite-adelic homomorphism

`fullFiniteAdelicMap = (targetToBase)_* : G₂(𝔸_f) ⟶ G^{ad}(𝔸_f)`,

the `𝔸_f`-points homomorphism of the production datum's own map of Shimura
pairs, with *no* restriction to any factor.

Two consequences are recorded.

* `fullFiniteAdelicMap_toTorus` exhibits the rejected construction as the
  literal restriction of the corrected one along the toric inclusion: the old
  homomorphism is `fullFiniteAdelicMap ∘ (fromTorus)_*`.
* Over the full group a kernel clause `∀ γ ∈ 𝒽₀, finiteAdelicMap γ = 1` would
  be unavailable — the kernel of `G₂(𝔸_f) → PGL₂(𝔸_f)` is central and contains
  no open subgroup.  This is why the field type `Va3FiniteAdelicMapCompatibility`
  now carries the weaker and sufficient clause `compactOpen_actsTrivially`,
  which is all its consumers ever use.  Here that clause is **proved**, not
  assumed: the image of the compact open subgroup
  `𝒽₀ = toricTargetPrimeToPFiniteAdelicLevel p hp c` under the actual
  finite-adelic homomorphism lands in the corresponding adjoint level
  `standardModularAdjointPrimeToPFiniteAdelicLevel p hp c`
  (`toricTargetPrimeToPFiniteAdelicLevel_mapsTo_adjoint`, a proved theorem of
  this repository), and the ambient integral model is already of that level.

The Hecke action `baseAction` of `G^{ad}(𝔸_f)` on the generic fibre of the
ambient model, its level-triviality `hbaseLevel` ([Va3, §3.2.3(1)]: the model
is a finite-level model of exactly that level) and the equivariance `hequiv`
of the generic Shimura morphism ([Va3, §2.4]) are arguments, exactly as the
ambient topological-group hypotheses of the field `H` are: pinned Mathlib has
no canonical Hecke action of a represented adelic point group, and this
development treats such actions and their functoriality as source data.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction
open StandardModularVa3FullHecke

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-! ## 1. The actual finite-adelic homomorphism `G₂(𝔸_f) ⟶ G(𝔸_f)` -/

/-- **The actual finite-adelic homomorphism of Va3 6.2.3**, on the *whole*
ambient group: the `𝔸_f`-points homomorphism of the production datum's own map
of Shimura pairs `targetToBase : G₂ = GL₂ × 𝔾ₘ ⟶ PGL₂` of Va3 §3.2.7(3).

Contrast `toricFiniteAdelicMap`, which is this homomorphism precomposed with
the toric inclusion and therefore identically trivial. -/
def fullFiniteAdelicMap :
    FullAmbientGroup →*
      M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing :=
  AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
    M.transferData.targetToBase

omit [Fact p.Prime] in
/-- **The rejected toric homomorphism is literally the restriction of the
corrected one** along the toric-factor inclusion `𝔾ₘ ⟶ G₂` of Va3 §3.2.7(3).

This is the precise sense in which the earlier round proved Va3 6.2.3's field
`P` "by restricting the whole ambient group to a factor known a priori to lie
in the kernel". -/
theorem fullFiniteAdelicMap_toTorus (g : ToricIdeleGroup) :
    M.fullFiniteAdelicMap
        (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
          ModularCurveToricTarget.fromTorus g) =
      M.toricFiniteAdelicMap g :=
  (AffineGroupHopf.Hom.pointsMap_comp (A := RationalFiniteAdeleRing)
    M.transferData.targetToBase ModularCurveToricTarget.fromTorus g).symm

omit [Fact p.Prime] in
/-- **The image of the actual compact open subgroup lies in the adjoint level**
of the same principal index.

This is the corrected replacement for Va3 6.2.3's kernel condition: the
compact open subgroup `𝒽₀ = toricTargetPrimeToPFiniteAdelicLevel p hp c` of the
full ambient group `G₂(𝔸_f)` is *not* contained in the kernel of
`G₂(𝔸_f) → G^{ad}(𝔸_f)` (that kernel is central and contains no open
subgroup), but its image is contained in the principal prime-to-`p` level
subgroup of `G^{ad}(𝔸_f)` at which the ambient integral model is taken. -/
theorem fullFiniteAdelicMap_mem_adjointLevel (c : ModularPrincipalLevelIndex p)
    (g : FullAmbientGroup)
    (hg : g ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp c).subgroup) :
    M.fullFiniteAdelicMap g ∈
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp c).subgroup :=
  toricTargetPrimeToPFiniteAdelicLevel_mapsTo_adjoint p hp c ⟨g, hg, rfl⟩

/-! ## 2. Va3 6.2.3's field `P` over the full ambient group -/

/-- **Va3 Lemma 6.2.3's field `P` at the actual modular production datum, over
the full prime-to-`p` ambient group.**

Informal source: Va3, Lemma 6.2.3 (the finite-adelic homomorphism
`G₂(𝔸_f^p) → G(𝔸_f^p)` induced by the map of Shimura pairs, and the
equivariance of the generic Shimura morphism) together with §2.4.

* `finiteAdelicMap` is `fullFiniteAdelicMap`, the `𝔸_f`-points homomorphism of
  the production datum's own `targetToBase`, defined on all of `G₂(𝔸_f)`.
* `compactOpen_actsTrivially`, the corrected clause, is **proved** from
  `fullFiniteAdelicMap_mem_adjointLevel` (a consequence of the repository's
  proved level-compatibility `toricTargetPrimeToPFiniteAdelicLevel_mapsTo_adjoint`)
  together with the source datum `hbaseLevel` that the ambient finite-level
  model is of the corresponding adjoint level.
* `targetGeneric_equivariant` is the source datum `hequiv` of Va3 §2.4, stated
  for the *nontrivial* full ambient action `targetFullAmbientAction`; it is no
  longer discharged by triviality of both sides. -/
def va3FiniteAdelicMapCompatibilityPFull
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (baseAction : FiniteLevel.HeckeAction
      (M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing)
      (ICMGeometry.genericFibreStruct
        M.transferData.baseModelOverTargetPrime.structureMorphism))
    (hbaseLevel : ∀ h ∈ (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p)).subgroup,
      baseAction h = 1)
    (hequiv : ∀ gamma : FullAmbientGroup,
      (M.targetFullAmbientAction chi gamma).toHom ≫
          M.transferData.targetGenericToBaseChangeLift =
        M.transferData.targetGenericToBaseChangeLift ≫
          (baseAction (M.fullFiniteAdelicMap gamma)).toHom) :
    Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataHFull chi htop hlc htd) where
  baseAmbientGroup :=
    M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing
  finiteAdelicMap := M.fullFiniteAdelicMap
  baseGenericAction := baseAction
  targetGeneric_equivariant := hequiv
  compactOpen_actsTrivially := fun gamma =>
    hbaseLevel _
      (M.fullFiniteAdelicMap_mem_adjointLevel
        (ModularPrincipalLevelIndex.three p hp five_le_p) gamma.1.1 gamma.2)

/-- The finite-adelic homomorphism carried by the rebuilt field `P` is the
actual one on the whole ambient group. -/
theorem va3PFull_finiteAdelicMap
    (chi : FullAmbientGroup →* Multiplicative (ZMod 2))
    (htop : @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology)
    (baseAction : FiniteLevel.HeckeAction
      (M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing)
      (ICMGeometry.genericFibreStruct
        M.transferData.baseModelOverTargetPrime.structureMorphism))
    (hbaseLevel : ∀ h ∈ (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p)).subgroup,
      baseAction h = 1)
    (hequiv : ∀ gamma : FullAmbientGroup,
      (M.targetFullAmbientAction chi gamma).toHom ≫
          M.transferData.targetGenericToBaseChangeLift =
        M.transferData.targetGenericToBaseChangeLift ≫
          (baseAction (M.fullFiniteAdelicMap gamma)).toHom) :
    (M.va3FiniteAdelicMapCompatibilityPFull chi htop hlc htd baseAction
        hbaseLevel hequiv).finiteAdelicMap = M.fullFiniteAdelicMap := rfl

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.fullFiniteAdelicMap_toTorus
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.fullFiniteAdelicMap_mem_adjointLevel
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3FiniteAdelicMapCompatibilityPFull
