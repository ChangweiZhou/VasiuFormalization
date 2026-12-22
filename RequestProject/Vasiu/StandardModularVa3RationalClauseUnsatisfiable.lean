import RequestProject.Vasiu.StandardModularVa3K0ClauseAtFixedBoundary
import RequestProject.Vasiu.StandardModularLevelThreeNotGeometricallyConnected

/-!
# The reflex-field form of Va3 6.2.3's connectedness clause is unsatisfiable at the modular indices

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.
* `Va3_src/Va3_2003.tex`, line 664: `K₀ = W(𝔽)[1/p]`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up`, component step.

`RequestProject/Vasiu/StandardModularLevelThreeNotGeometricallyConnected.lean`
proves that the fine level-three modular base `Spec CoordinateRing` is *not*
geometrically connected over `ℚ`, and that neither is any of its represented
connected components; `StandardModularFixedBoundaryComponentVacuity` transports
that to the fixed modular generic scheme
`StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety` at a chosen
healthy-regular test class.  Both statements are attached to a *named* generic
object.  This module removes that restriction, so that the refutation is
available at the indices at which the formalization actually consumes the
clause:

* `not_geometricallyConnected_modularGeneric` — for **every** generic Shimura
  variety of the fixed modular boundary at the modular reflex prime, and every
  represented connected component of it, the composite with the structure
  morphism to the *arithmetic generic base* `Spec Frac(O_(v))` fails to be
  geometrically connected;
* `not_geometricallyConnected_targetGenericComponent` — the same statement at
  the target index of an arbitrary transfer datum over the fixed modular
  boundary, which is the exact hypothesis `hC` of
  `Va3GenericComponentComparison.ofGeometricallyConnected` and of
  `M1Production.fixedModularVa3GenericComponentComparison`;
* `not_geometricallyConnected_modularTargetCanonicalComponent` — in particular
  for the canonically selected component
  `StandardModularFixedModelBoundary.modularTargetCanonicalComponent`.

The consequence is the precise justification of the route taken in
`StandardModularVa3K0ClauseAtFixedBoundary`: at the modular indices the clause
of Va3 6.2.3 *cannot* be taken over the target reflex field, so the
`hC`-based producers of Va3's field `C` are vacuous there, and the clause has
to be taken at `K₀`, where `hK0_of_fixedBoundary` proves it.

The transport uses only the two facts established last round: at the modular
reflex prime the arithmetic generic base is `Spec ℚ` and the generic object is
the fine level-three scheme (`exists_iso_modularGeneric`), and that object is
connected (`connectedSpace_modularGenericShimuraVariety`), so its unique
represented component is the whole scheme.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularVa3RationalClause

open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularVa3K0Clause

variable (p : ℕ) (hp : p.Prime) [Fact p.Prime]

/-- **No connected component of a fixed-boundary modular generic Shimura variety
at the modular reflex prime is geometrically connected over the arithmetic
generic base.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of Va3
Lemma 6.2.3 (line 4712) — read, incorrectly, over the reflex field instead of
over `K₀`.  At the modular indices the arithmetic generic base is `Spec ℚ`, the
generic object is the fine level-three modular scheme, and that scheme acquires
its two cyclotomic components already over `K₀`; so the reflex-field reading is
false.

The reflex prime is taken to be any prime equal to the modular one, so that the
statement applies at the base, cover and target primes of a transfer datum
without transporting the dependent index. -/
theorem not_geometricallyConnected_modularGeneric (hp3 : p ≠ 3)
    (v : ReflexPrimeDatum (boundary.reflexField (.adjoint))) (hv : v = basePrime p hp)
    (C : SchemeConnectedComponent
      (modularGenericShimuraVariety p hp (boundary.reflexField (.adjoint)) v).carrier) :
    ¬ geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫
        (modularGenericShimuraVariety p hp (boundary.reflexField (.adjoint))
          v).structureMorphism) := by
  intro hgeo
  obtain ⟨ψ, σ, hsq⟩ := exists_iso_modularGeneric p hp v hv
  haveI : IsOpenImmersion C.inclusion := C.isOpenImmersion
  haveI : ConnectedSpace
      (modularGenericShimuraVariety p hp (boundary.reflexField (.adjoint)) v).carrier :=
    connectedSpace_modularGenericShimuraVariety p hp _ _
  haveI : IsIso C.inclusion :=
    isIso_of_isOpenImmersion_of_range_eq_connectedComponent C.inclusion C.point
      C.range_eq_connectedComponent
  have h1 : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (modularGenericShimuraVariety p hp (boundary.reflexField (.adjoint))
        v).structureMorphism := by
    have := MorphismProperty.RespectsIso.precomp
      (P := geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)) (inv C.inclusion) _ hgeo
    simpa using! this
  have h2 := MorphismProperty.RespectsIso.postcomp
    (P := geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)) σ.hom _ h1
  rw [hsq] at h2
  have h3 : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ
        StandardModularFineLevelThreeScheme.CoordinateRing))) := by
    have := MorphismProperty.RespectsIso.precomp
      (P := geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)) (inv ψ.hom) _ h2
    simpa using! this
  exact StandardModularLevelThreeGenericComponent.not_geometricallyConnected_levelThreeBase
    (p := p) hp3 h3

variable {p hp}
variable {Lb : GoodEmbeddingBoundary}

/-- **Va3 6.2.3's connectedness clause, read over the target reflex field, is
unsatisfiable at the fixed modular boundary.**

Informal source: Va3 Lemma 6.2.3, line 4712.  For every transfer datum over the
fixed modular boundary whose reflex prime is the modular one, and every
represented connected component `C` of the target generic Shimura variety, the
hypothesis

  `geometrically ConnectedSpace (C.inclusion ≫ structureMorphism)`

fails.  This is exactly the hypothesis `hC` of
`Va3GenericComponentComparison.ofGeometricallyConnected`,
`Va3GenericComponentComparison.ofGeometricallyConnectedOfIsIso` and
`M1Production.fixedModularVa3GenericComponentComparison`, so those producers of
Va3's field `C` are vacuous at the modular indices, and the clause has to be
taken at `K₀` as in `StandardModularVa3K0Clause.hK0_of_fixedBoundary`. -/
theorem not_geometricallyConnected_targetGenericComponent
    (D : CorrectedPreabelianTransferData p hp boundary Lb (modularModelGeometryBoundary p hp))
    (hbase : D.basePrime = basePrime p hp) (hp3 : p ≠ 3)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    ¬ geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism) :=
  not_geometricallyConnected_modularGeneric p hp hp3 D.targetPrime
    ((StandardModularVa3Arithmetic.targetPrime_eq D).trans hbase) C

/-- **In particular Va3's canonically selected target component is not
geometrically connected over the target reflex field.**

Informal source: Va3 Lemma 6.2.3, line 4712, *"let `C` be a connected component
of ..."*.  The component chosen at the fixed modular boundary is the whole
(connected) generic object; even so, the reflex-field reading of the clause
fails for it. -/
theorem not_geometricallyConnected_modularTargetCanonicalComponent
    (D : CorrectedPreabelianTransferData p hp boundary Lb (modularModelGeometryBoundary p hp))
    (hbase : D.basePrime = basePrime p hp) (hp3 : p ≠ 3) :
    ¬ geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      ((modularTargetCanonicalComponent D).inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism) :=
  not_geometricallyConnected_targetGenericComponent D hbase hp3 _

end StandardModularVa3RationalClause
end VasiuICM
