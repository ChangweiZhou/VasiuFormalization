import RequestProject.Vasiu.StandardModularVa3TargetCompactQuotient

/-!
# Va3 6.2.3's field `P` at the actual modular production

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the compact open subgroup `𝒽₀` is chosen
  *inside the kernel* of the finite-adelic homomorphism `G₂(𝔸_f^p) → G(𝔸_f^p)`
  induced by the map of Shimura pairs `(G₂,X₂) → (G,X)`, and the generic Shimura
  morphism is equivariant for that homomorphism.
* `Va3_src/Va3_2003.tex`, §3.2.7(3): the toric-part replacement
  `G₂ = G₁ × 𝔾ₘ`, whose `𝔾ₘ`-factor is the one acting on connected components.
* `Va3_src/Va3_2003.tex`, §2.4: functoriality of Shimura varieties along a map
  of Shimura pairs.

## What is constructed

`ActualModularProductionInput.va3FiniteAdelicMapCompatibilityP` is **Va3 6.2.3's
field `P`** at the actual modular production datum.

The finite-adelic homomorphism is *induced*, not supplied abstractly: it is the
`𝔸_f`-points homomorphism (`AffineGroupHopf.Hom.pointsMap`) of the actual
composite of represented `ℚ`-group morphisms

`𝔾ₘ ⟶ G₂ = GL₂ × 𝔾ₘ --(targetToBase)--> G^ad`,

where the second arrow is the production datum's own map of Shimura pairs
`M.transferData.targetToBase` and the first is the toric-factor inclusion
`ModularCurveToricTarget.fromTorus` constructed here from the universal property
of the represented direct product.

Because Va3's target group is the *product* `GL₂ × 𝔾ₘ` and its map to the
adjoint group factors through the `GL₂`-projection (`toAdjoint = adjointQuotient
∘ directProductFst`), the composite through the toric factor is the trivial
morphism of represented groups; this is proved here at the level of coordinate
algebras (`ModularCurveToricTarget.fromTorus_toAdjoint_coord`) and hence on
`𝔸_f`-points (`ModularCurveToricTarget.pointsMap_toAdjoint_fromTorus`).  It is
exactly Va3's requirement that the toric level `𝒽₀` lie in the kernel of
`G₂(𝔸_f^p) → G(𝔸_f^p)`, here *proved* for the actual groups rather than
assumed.

The natural prime-to-`p` Hecke action of `G^ad(𝔸_f)` on the generic fibre of
the ambient integral model `𝓜` is an argument, exactly as the ambient
topological-group hypotheses are arguments of the field `H`: pinned Mathlib has
no canonical Hecke action of a represented adelic point group, and this
development treats such actions as source data ([Va3, §3.2.3(1)]).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace ModularCurveToricTarget

open TensorProduct

/-- **The toric-factor inclusion `𝔾ₘ ⟶ G₂ = GL₂ × 𝔾ₘ`** of Va3 §3.2.7(3), as an
actual morphism of represented `ℚ`-groups: the pair of the trivial morphism to
`GL₂` and the identity of `𝔾ₘ`. -/
noncomputable def fromTorus :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup ℚ) group :=
  AffineGroupHopf.tensorLift
    ((Bialgebra.unitBialgHom ℚ (AffineGroupHopf.multiplicativeGroup ℚ).Coord).comp
      (Bialgebra.counitBialgHom ℚ ModularCurveShimura.rationalGroup.Coord))
    (BialgHom.id ℚ (AffineGroupHopf.multiplicativeGroup ℚ).Coord)

/-- **The composite `𝔾ₘ ⟶ G₂ ⟶ G^ad` is the trivial morphism**, on coordinate
algebras: the map to the adjoint group factors through the `GL₂`-projection,
which kills the toric factor.  This is the group-theoretic content of Va3's
choice of `𝒽₀` inside the kernel of `G₂(𝔸_f^p) → G(𝔸_f^p)`. -/
theorem fromTorus_toAdjoint_coord (x : ModularCurveShimura.adjointGroup.Coord) :
    (AffineGroupHopf.Hom.comp toAdjoint fromTorus) x =
      algebraMap ℚ (AffineGroupHopf.multiplicativeGroup ℚ).Coord
        (Coalgebra.counit x) := by
  have hcounit : Coalgebra.counit (R := ℚ) (GL2Adjoint.adjointQuotient x) =
      Coalgebra.counit (R := ℚ) x :=
    LinearMap.congr_fun
      (CoalgHomClass.counit_comp
        (GL2Adjoint.adjointQuotient :
          ModularCurveShimura.adjointGroup.Coord →ₐc[ℚ]
            ModularCurveShimura.rationalGroup.Coord)) x
  show ((Bialgebra.unitBialgHom ℚ (AffineGroupHopf.multiplicativeGroup ℚ).Coord).comp
        (Bialgebra.counitBialgHom ℚ ModularCurveShimura.rationalGroup.Coord))
        (GL2Adjoint.adjointQuotient x) *
      (BialgHom.id ℚ (AffineGroupHopf.multiplicativeGroup ℚ).Coord)
        (1 : (AffineGroupHopf.multiplicativeGroup ℚ).Coord) =
    algebraMap ℚ (AffineGroupHopf.multiplicativeGroup ℚ).Coord (Coalgebra.counit x)
  simp only [hcounit, BialgHom.id_apply, mul_one, BialgHom.comp_apply,
    Bialgebra.counitBialgHom_apply]
  rfl

/-- **On `𝔸_f`-points, the induced homomorphism `𝔾ₘ(𝔸_f) → G^ad(𝔸_f)` is
trivial.**  Va3 6.2.3 requires the compact open level `𝒽₀` to lie in the kernel
of the finite-adelic homomorphism; for the actual toric factor of Va3 §3.2.7(3)
the whole factor does. -/
theorem pointsMap_toAdjoint_fromTorus
    (g : (AffineGroupHopf.multiplicativeGroup ℚ).Points RationalFiniteAdeleRing) :
    AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        (AffineGroupHopf.Hom.comp toAdjoint fromTorus) g = 1 := by
  refine AffineGroupHopf.Points.ext fun x => ?_
  show g ((AffineGroupHopf.Hom.comp toAdjoint fromTorus) x) =
    (1 : ModularCurveShimura.adjointGroup.Points RationalFiniteAdeleRing) x
  rw [fromTorus_toAdjoint_coord, AffineGroupHopf.Points.one_apply]
  exact (AffineGroupHopf.Points.toAlgHom g).commutes _

end ModularCurveToricTarget

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularVa3GenericBoundaryComponent
open StandardModularVa3ComponentAction

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-- The map of Shimura pairs carried by the actual production datum is the
actual modular one, `G₂ = GL₂ × 𝔾ₘ ⟶ PGL₂`, of Va3 §3.2.7(3). -/
theorem transferData_targetToBase :
    M.transferData.targetToBase = ModularCurveToricTarget.toAdjoint := rfl

/-- **The actual finite-adelic homomorphism `G₂(𝔸_f) ⟶ G(𝔸_f)` of Va3 6.2.3**,
induced by the production datum's own map of Shimura pairs `targetToBase`
precomposed with the toric-factor inclusion of Va3 §3.2.7(3). -/
def toricFiniteAdelicMap :
    ToricIdeleGroup →*
      M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing :=
  AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
    (AffineGroupHopf.Hom.comp M.transferData.targetToBase
      ModularCurveToricTarget.fromTorus)

/-- The induced finite-adelic homomorphism is trivial on the toric factor, which
is Va3's kernel condition for the compact open level `𝒽₀`. -/
theorem toricFiniteAdelicMap_eq_one (g : ToricIdeleGroup) :
    M.toricFiniteAdelicMap g = 1 :=
  ModularCurveToricTarget.pointsMap_toAdjoint_fromTorus g

/-- **Va3 Lemma 6.2.3's field `P` at the actual modular production datum.**

Informal source: Va3, Lemma 6.2.3 — the finite-adelic homomorphism
`G₂(𝔸_f^p) → G(𝔸_f^p)` induced by the map of Shimura pairs, the equivariance of
the generic Shimura morphism, and the requirement that `𝒽₀` lie in its kernel.

* `finiteAdelicMap` is `toricFiniteAdelicMap`, the `𝔸_f`-points homomorphism of
  the actual composite of represented group morphisms, the second of which is
  the production datum's own `targetToBase`.
* `compactOpen_actsTrivially` is proved from `toricFiniteAdelicMap_eq_one`.
* `targetGeneric_equivariant` is proved from the triviality of both sides: the
  ambient component action is the identity at this level (class-set theorem)
  and the induced finite-adelic homomorphism is trivial.

The argument `baseAction` is the natural Hecke action of `G^ad(𝔸_f)` on the
generic fibre of the ambient integral model `𝓜` ([Va3, §3.2.3(1)]); like the
ambient topological-group hypotheses of the field `H`, this development treats
such actions of represented adelic point groups as source data. -/
def va3FiniteAdelicMapCompatibilityP
    (htop : @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _)
    (hlc : @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (htd : @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology)
    (baseAction : FiniteLevel.HeckeAction
      (M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing)
      (ICMGeometry.genericFibreStruct
        M.transferData.baseModelOverTargetPrime.structureMorphism)) :
    Va3FiniteAdelicMapCompatibility M.transferData
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData)
      M.va3ComponentComparisonC
      (M.va3TargetComponentStabilizerDataH htop hlc htd) where
  baseAmbientGroup :=
    M.transferData.hodgeCover.adjointGroup.Points RationalFiniteAdeleRing
  finiteAdelicMap := M.toricFiniteAdelicMap
  baseGenericAction := baseAction
  targetGeneric_equivariant := by
    intro gamma
    have hA : ((M.va3TargetComponentStabilizerDataH htop hlc htd).ambientGenericAction
        gamma).toHom = 𝟙 M.transferData.targetGenericShimuraVariety.carrier :=
      congrArg FiniteLevel.AutOver.toHom ((M.targetAmbientAction).2 gamma)
    have hB : (baseAction (M.toricFiniteAdelicMap gamma)).toHom =
        𝟙 (ICMGeometry.genericFibre
          M.transferData.baseModelOverTargetPrime.structureMorphism) := by
      rw [M.toricFiniteAdelicMap_eq_one gamma, map_one]
      rfl
    show ((M.va3TargetComponentStabilizerDataH htop hlc htd).ambientGenericAction
          gamma).toHom ≫ M.transferData.targetGenericToBaseChangeLift =
        M.transferData.targetGenericToBaseChangeLift ≫
          (baseAction (M.toricFiniteAdelicMap gamma)).toHom
    rw [hA, hB]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  compactOpen_actsTrivially := fun gamma =>
    (congrArg (fun z => baseAction z)
      (M.toricFiniteAdelicMap_eq_one gamma.1.1)).trans (map_one baseAction)

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM
