import RequestProject.Vasiu.StandardModularBaseModelObstruction

/-!
# Why Va3 6.2.3's component comparison cannot be produced from the boundary alone

Informal source reference.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: the paragraph in which a
  connected component `C` of the target Shimura variety is chosen, extended to
  the reflex-generated finite Galois base, matched with a component on the
  auxiliary Hodge-cover side, and compared over `K₀`.  This repository carries
  that paragraph as the structure
  `VasiuICM.Va3GenericComponentComparison`, whose very first field
  `targetComponentOverBase` is a *represented* connected component of
  `D.targetGenericShimuraVariety.carrier`.

`RequestProject/Conditional/Va3ComponentGeometricConnectedness.lean` reduces the
whole of that structure to two geometric inputs (a chosen component and its
geometric connectedness over the generic base), and
`RequestProject/Vasiu/M1Production.lean` applies that reduction at the exact
modular production index.  This module records why the *first* of those inputs
cannot itself be constructed while the model-geometry boundary `B` remains a
parameter of the production.

The reason is not a missing modular-curve theorem.  A `ModelGeometryBoundary`
is free to interpret every generic Shimura variety by any scheme whatsoever,
and `StandardModularBaseModelObstruction.emptyGenericBoundary` is an actual
boundary interpreting all of them by the empty scheme.  A represented
connected component carries an actual point of its carrier and an actual
morphism into the ambient scheme, so over that boundary there is *no*
represented connected component at any index at all.  Hence no function of `B`
alone (and, a fortiori, no modular-curve theorem) can supply
`targetComponentOverBase`.

The frontier this exposes is therefore a contract frontier, identical in kind
to the one recorded in `StandardModularBaseModelObstruction`: the generic
Shimura varieties consumed on the modular production path have to be *actual*
constructed objects before Va3 6.2.3's component clause can be discharged at
the production index.

Nothing here weakens the production: the boundary below is used only as a
counterexample.
-/

noncomputable section
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace StandardModularComponentComparisonObstruction

open ModularCurveLiteralSemantics StandardModularBaseModelObstruction

/-- **An empty scheme has no represented connected component.**

Informal source: the notion of a connected component used in Va3 Lemma 6.2.3 is
a nonempty open and closed subscheme; the repository records that nonemptiness
by the field `SchemeConnectedComponent.point`.  So an empty ambient scheme
admits none. -/
theorem isEmpty_schemeConnectedComponent {X : Scheme.{0}} [IsEmpty X] :
    IsEmpty (SchemeConnectedComponent X) :=
  ⟨fun C => (inferInstance : IsEmpty X).elim (C.inclusion.base C.point)⟩

/-- **Over the degenerate boundary no index has a represented connected
component.**

Informal source: the choice of the component `C` in Va3 Lemma 6.2.3, line 4712.
`emptyGenericBoundary` is an actual `ModelGeometryBoundary` whose generic
Shimura varieties are all the empty scheme, so that choice cannot be made
there. -/
theorem isEmpty_component_emptyGenericBoundary
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    IsEmpty (SchemeConnectedComponent
      (emptyGenericBoundary.genericShimuraVariety G H X E w).carrier) :=
  isEmpty_schemeConnectedComponent (X := emptyScheme)

/-- **The component of Va3 6.2.3 is not a function of the model-geometry
boundary.**

Informal source: Va3 Lemma 6.2.3, line 4712, the choice of the connected
component `C` of the target Shimura variety.

There is an actual model-geometry boundary at which *no* index admits a
represented connected component.  Consequently a declaration of the shape

    ∀ (B : ModelGeometryBoundary boundary) …,
      SchemeConnectedComponent (B.genericShimuraVariety … ).carrier

is false, and the field `Va3GenericComponentComparison.targetComponentOverBase`
cannot be discharged internally while `B` remains a parameter of the modular
production.  It can only be removed by first replacing the boundary's generic
Shimura varieties at the production indices by actual constructed schemes. -/
theorem exists_boundary_without_generic_components :
    ∃ B : ModelGeometryBoundary.{0} boundary,
      ∀ (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum)
        (E : ReflexNumberField) (w : ReflexPrimeDatum E),
        IsEmpty (SchemeConnectedComponent
          (B.genericShimuraVariety G H X E w).carrier) :=
  ⟨emptyGenericBoundary, isEmpty_component_emptyGenericBoundary⟩

/-- **The same statement in refutation form.**

Informal source: as above.  No uniform construction produces Va3 6.2.3's
selected target component from the boundary and the index alone. -/
theorem not_forall_exists_component (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    ¬ ∀ B : ModelGeometryBoundary.{0} boundary,
        Nonempty (SchemeConnectedComponent
          (B.genericShimuraVariety ModularCurveShimura.adjointGroup
            (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
              (ModularPrincipalLevelIndex.three p hp five_le_p))
            (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier) := by
  intro h
  obtain ⟨B, hB⟩ := exists_boundary_without_generic_components
  exact (hB ModularCurveShimura.adjointGroup _ (.adjoint)
    (boundary.reflexField (.adjoint)) (basePrime p hp)).elim (h B).some

end StandardModularComponentComparisonObstruction
end VasiuICM
