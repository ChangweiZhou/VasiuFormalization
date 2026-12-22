import RequestProject.Conditional.Va3GaloisBaseSourceModel
import RequestProject.Vasiu.StandardModularFineLevelThreeIrreducible
import RequestProject.Vasiu.StandardModularMarkedPeriodComparison
import RequestProject.Vasiu.StandardModularLevelThreeGenericScheme

/-!
# The canonical connected component of the fine level-three modular base

Va3, Lemma 6.2.3 (`Va3_src/Va3_2003.tex`, line 4712) begins by *choosing* a
connected component `C` of the target generic Shimura variety over the target
reflex field.  In this repository that choice used to be a caller parameter of
the modular producer, and `StandardModularComponentComparisonObstruction`
records that it cannot be supplied uniformly in an abstract model-geometry
boundary.

At the fixed modular boundary the target generic object is the fixed rational
fine level-three modular scheme, and that scheme is now known to be irreducible
over `ℚ` (`StandardModularFineLevelThreeIrreducible.instIsDomainCoordinateRing`).
Hence:

* its underlying space is connected (`connectedSpace_levelThreeScheme`), so
* it has exactly one connected component, namely the whole scheme, and
* the component *containing the standard Hodge/CM base point* — the point
  classifying the marked one-third-period basis of the CM elliptic curve with
  period `τ = i`, `cmSchemePoint` — is that component
  (`levelThreeCanonicalComponent`).

So Va3's choice is implemented canonically, from an actual point of the actual
scheme, with no caller parameter.

The *negative* half of the audit is recorded in the companion module
`RequestProject/Vasiu/StandardModularLevelThreeNotGeometricallyConnected.lean`
(`not_geometricallyConnected_of_component`): no connected component of the fine
level-three base is geometrically connected over `ℚ`, because the base change
to Va3's comparison base `K₀` is disconnected
(`StandardModularVa3ComparisonBase.not_preconnectedSpace_base_K0`).  This is why
the component clause of Va3 6.2.3 has to be established over `K₀` and cannot be
obtained from a `ℚ`-level geometric-connectedness hypothesis.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularLevelThreeGenericComponent

open StandardModularFineLevelThreeScheme StandardModularFineLevelThreeIrreducible

/-! ## The whole scheme as a represented connected component -/

/-- **A connected scheme is its own connected component.**  The inclusion is
the identity, and the range of the identity is the whole space, which in a
connected space is the connected component of any of its points. -/
def wholeSchemeComponent (X : Scheme.{0}) [ConnectedSpace X] (x : X) :
    SchemeConnectedComponent X where
  carrier := X
  inclusion := 𝟙 X
  point := x
  range_eq_connectedComponent := by
    have h : Set.range (𝟙 X : X ⟶ X).base = Set.univ := by simp
    rw [h, PreconnectedSpace.connectedComponent_eq_univ]

@[simp] theorem wholeSchemeComponent_inclusion (X : Scheme.{0}) [ConnectedSpace X] (x : X) :
    (wholeSchemeComponent X x).inclusion = 𝟙 X := rfl

/-- **Every represented connected component of a connected scheme is the whole
scheme**: its inclusion is surjective on points. -/
theorem surjective_inclusion_of_connected {X : Scheme.{0}} [ConnectedSpace X]
    (C : SchemeConnectedComponent X) : Function.Surjective C.inclusion.base := by
  intro y
  have h := C.range_eq_connectedComponent
  rw [PreconnectedSpace.connectedComponent_eq_univ] at h
  have : y ∈ Set.range C.inclusion.base := by rw [h]; exact Set.mem_univ y
  exact this

/-! ## The fine level-three base is connected -/

/-- **The fixed fine level-three modular base is connected over `ℚ`.**  Its
coordinate ring is a domain, so its spectrum is irreducible, hence connected. -/
instance connectedSpace_levelThreeScheme :
    ConnectedSpace (Spec (CommRingCat.of CoordinateRing)) := by
  have : IrreducibleSpace (PrimeSpectrum CoordinateRing) := inferInstance
  infer_instance

/-! ## The standard Hodge/CM base point -/

/-- The CM period `τ = i` of the standard Hodge base point. -/
def cmPeriod : StandardModularPeriodCoordinate.NonRealComplex :=
  ⟨Complex.I, by simp⟩

/-- The standard Hodge base point of the modular Hodge domain: the complex
structure with period `τ = i`. -/
def cmHodgePoint : ModularCurveShimura.HodgeDomain :=
  StandardModularPeriodCoordinate.hodgePointOfPeriod cmPeriod

/-- The complex point of the fine level-three modular base classifying the
marked one-third-period basis at the standard Hodge/CM base point. -/
def cmClassifyingMap : CoordinateRing →ₐ[ℚ] ℂ :=
  StandardModularPeriodUniformization.markedPeriodClassifyingMap cmHodgePoint

/-- The corresponding actual point of the fine level-three scheme: the image of
the closed point of `Spec ℂ` under the standard Hodge/CM classifying map. -/
def cmSchemePoint : PrimeSpectrum CoordinateRing :=
  PrimeSpectrum.comap (cmClassifyingMap : CoordinateRing →+* ℂ) ⟨⊥, Ideal.isPrime_bot⟩

/-- **Va3 6.2.3's chosen component, implemented canonically.**

The connected component of the fixed fine level-three modular base containing
the standard Hodge/CM base point.  Since the base is irreducible over `ℚ`, this
component is the whole scheme; in particular it is constructed from an actual
point of an actual scheme and is not a caller parameter. -/
def levelThreeCanonicalComponent :
    SchemeConnectedComponent (Spec (CommRingCat.of CoordinateRing)) :=
  wholeSchemeComponent _ cmSchemePoint

@[simp] theorem levelThreeCanonicalComponent_inclusion :
    levelThreeCanonicalComponent.inclusion = 𝟙 _ := rfl

@[simp] theorem levelThreeCanonicalComponent_point :
    levelThreeCanonicalComponent.point = cmSchemePoint := rfl

end StandardModularLevelThreeGenericComponent
end VasiuICM
