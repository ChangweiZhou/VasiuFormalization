import RequestProject.Conditional.QuotientBaseGeometry
import RequestProject.Concrete.TwoIdealQuotientEqualizer

/-!
# Effectivity of the corrected-AE.3 two-component base cover

The `IND` reduction supplies two exhaustive component indices.  Since the
source component ideals have total intersection zero, those two ideals have
binary intersection zero.  The concrete two-ideal equalizer theorem therefore
identifies the global base ring with compatible functions on the two quotient
bases.
-/

namespace VasiuICM

universe u v

open QuotientBaseGeometry

namespace QuotientBaseGeometry.ComponentIdealFamily

variable {R : Type u} [CommRing R] {Index : Type v}
variable (I : ComponentIdealFamily R Index)
variable (left right : Index)
variable (exhaustive : ∀ i : Index, i = left ∨ i = right)

include exhaustive

/-- In an exhaustive two-component reduction the two selected component
ideals intersect trivially. -/
theorem selected_inf_eq_bot : I.ideal left ⊓ I.ideal right = ⊥ := by
  rw [TwoIdealQuotientEqualizer.inf_eq_iInf_of_exhaustive
    I.ideal left right exhaustive]
  exact I.iInf_ideal_eq_bot

/-- Compatible scalar pairs on the two selected components. -/
abbrev TwoComponentBaseEqualizer :=
  TwoIdealQuotientEqualizer.Compatible (I.ideal left) (I.ideal right)

/-- The global base ring is canonically reconstructed from the two quotient
component bases and their common overlap. -/
noncomputable def baseEquivTwoComponentEqualizer :
    R ≃+* I.TwoComponentBaseEqualizer left right :=
  TwoIdealQuotientEqualizer.baseEquivCompatible
    (I.ideal left) (I.ideal right)
    (I.selected_inf_eq_bot left right exhaustive)

@[simp]
theorem baseEquivTwoComponentEqualizer_apply (r : R) :
    I.baseEquivTwoComponentEqualizer left right exhaustive r =
      TwoIdealQuotientEqualizer.fromBase
        (I.ideal left) (I.ideal right) r :=
  TwoIdealQuotientEqualizer.baseEquivCompatible_apply
    (I.ideal left) (I.ideal right)
    (I.selected_inf_eq_bot left right exhaustive) r

end QuotientBaseGeometry.ComponentIdealFamily

end VasiuICM
