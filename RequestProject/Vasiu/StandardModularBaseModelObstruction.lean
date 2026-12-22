import RequestProject.Vasiu.ModularCurveLiteralSemantics

/-!
# Why the base integral canonical model cannot be constructed internally

The modular production caller still supplies `baseModel`, `baseModel_isICM`,
`baseTower`, and the two deep cover clauses.  It is natural to ask whether the
first two could also be *constructed*, as the cover normalization now is.  They
cannot, and the obstruction is not a missing theorem about modular curves: it
is a property of the contract itself.

`ModelGeometryBoundary.IsIntegralCanonicalModel` asks for an actual isomorphism
between the generic fibre of the model and the carrier of the *boundary's*
generic Shimura variety.  The production is universally quantified over that
boundary, and a `ModelGeometryBoundary` is free to interpret every generic
Shimura variety by any scheme whatsoever.  This module exhibits one such
boundary — all generic Shimura varieties are the empty scheme — and proves
that over it **no** integral model at the modular index is an integral
canonical model, since a faithfully flat model has a nonempty generic fibre.

Consequently a declaration of the shape

    ∀ (B : ModelGeometryBoundary boundary), ∃ M, B.IsIntegralCanonicalModel …

is false, and `baseModel_isICM` cannot be discharged internally while `B`
remains a parameter: it can only be removed by first fixing a boundary whose
generic Shimura varieties are constructed, which is a separate (and much
larger) task than the normalization construction carried out in
`StandardModularCoverNormalization`.

Nothing here weakens the production: the boundary below is used only as a
counterexample.
-/

noncomputable section
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace StandardModularBaseModelObstruction

open ModularCurveLiteralSemantics

/-- The empty scheme `Spec 0`, used as a degenerate interpretation of the
generic Shimura variety. -/
abbrev emptyScheme : Scheme.{0} := Spec (CommRingCat.of PUnit.{1})

instance : IsEmpty (emptyScheme : Scheme.{0}) :=
  inferInstanceAs (IsEmpty ↥(Spec (CommRingCat.of PUnit.{1})))

/-- **A model-geometry boundary interpreting every generic Shimura variety by
the empty scheme.**

Every clause of `ModelGeometryBoundary` is genuinely exhibited: the test class
is the smooth test class, and Deligne functoriality is the (unique) morphism
out of the initial scheme, which is automatically integral. -/
def emptyGenericBoundary : ModelGeometryBoundary.{0} boundary where
  healthyRegularTestClass := fun _ w =>
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  genericShimuraVariety := fun _ _ _ _ w =>
    { testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
      carrier := emptyScheme
      structureMorphism :=
        specPUnitIsInitial.to (ICMGeometry.genericBase w.localRing) }
  genericShimuraVariety_testClass := by
    intros
    rfl
  finiteMapFunctoriality := by
    intro G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂ f
    exact
      { hom := specPUnitIsInitial.to _
        commutes := specPUnitIsInitial.hom_ext _ _
        integral := inferInstance }

/-- The generic Shimura variety of the degenerate boundary is the empty
scheme, at every index. -/
@[simp] theorem emptyGenericBoundary_carrier
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    (emptyGenericBoundary.genericShimuraVariety G H X E w).carrier = emptyScheme := rfl

/-- **A faithfully flat integral model has a nonempty generic fibre.**

The base `Spec O` of a reflex-prime local ring is nonempty, and surjectivity
of the structure morphism produces a point of the model above any point of the
generic base; the two agree in `Spec O`, so the fibre product has a point. -/
theorem nonempty_genericFibre_of_surjective {O : Type} [CommRing O] [Nontrivial O]
    {M : Scheme.{0}} (f : M ⟶ ICMGeometry.baseScheme O) (hf : Surjective f) :
    Nonempty (ICMGeometry.genericFibre f) := by
  obtain ⟨k⟩ : Nonempty ↥(ICMGeometry.genericBase O) := by
    have : Nonempty ↥(Spec (CommRingCat.of (FractionRing O))) := inferInstance
    exact this
  obtain ⟨m, hm⟩ := hf.1 ((ICMGeometry.genericInclusion O).base k)
  obtain ⟨z, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback
      (f := f) (g := ICMGeometry.genericInclusion O) m k hm
  exact ⟨z⟩

/-- **No integral model is an integral canonical model over the degenerate
boundary.**

At the exact modular index of the production's `baseModel_isICM`, the
degenerate boundary admits no integral canonical model at all: the required
generic-fibre isomorphism would make a nonempty generic fibre empty. -/
theorem not_isIntegralCanonicalModel_emptyGenericBoundary
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p)
    (M : IntegralModelScheme (basePrime p hp).localRing) :
    ¬ emptyGenericBoundary.IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) M := by
  rintro ⟨e, he⟩
  obtain ⟨z⟩ := nonempty_genericFibre_of_surjective M.structureMorphism he.surjective
  exact (inferInstance : IsEmpty (emptyScheme : Scheme.{0})).elim (e.hom.base z)

/-- **The base integral canonical model is not internally constructible.**

There is no way to produce, for every model-geometry boundary, an integral
model at the modular index satisfying that boundary's integral-canonical-model
predicate.  Hence `baseModel` together with `baseModel_isICM` cannot be
removed from the modular production caller while the boundary remains a
parameter — unlike the five cover-normalization arguments, which are now
constructed. -/
theorem not_forall_exists_baseModel
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    ¬ ∀ (B : ModelGeometryBoundary.{0} boundary),
        ∃ M : IntegralModelScheme (basePrime p hp).localRing,
          B.IsIntegralCanonicalModel ModularCurveShimura.adjointGroup
            (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
              (ModularPrincipalLevelIndex.three p hp five_le_p))
            (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) M := by
  intro h
  obtain ⟨M, hM⟩ := h emptyGenericBoundary
  exact not_isIntegralCanonicalModel_emptyGenericBoundary p hp five_le_p M hM

end StandardModularBaseModelObstruction
end VasiuICM
