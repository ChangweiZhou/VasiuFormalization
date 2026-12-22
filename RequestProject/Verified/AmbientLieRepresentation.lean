import RequestProject.Verified.MixedTensorInfinitesimalAction

/-!
# Genuine ambient Lie representations

This restores the bracket-preserving ambient infinitesimal representation used
in §3 and Lemma `lem:tangent` of `Vasiu_integral_models_streamlined.tex`, while
retaining `AmbientLinearRepresentation` as its underlying linear interface.
-/

universe uK uH uM
-- Mathlib v4.31: the commutator Lie ring on an associative ring is no longer a global instance.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace VasiuICM

variable (k : Type uK) (H : Type uH) (M : Type uM)
variable [CommRing k] [LieRing H] [LieAlgebra k H]
variable [AddCommGroup M] [Module k M]

/-- **Ambient Lie representation — §3 and Lemma `lem:tangent`.**  The source's
ambient infinitesimal action preserves Lie brackets, not merely linear
combinations. -/
structure AmbientLieRepresentation where
  action : H →ₗ⁅k⁆ Module.End k M

namespace AmbientLieRepresentation

/-- Forgetting bracket compatibility gives the previously established linear
interface for the source's actual tensor variations. -/
def toAmbientLinearRepresentation (A : AmbientLieRepresentation k H M) :
    AmbientLinearRepresentation k H M where
  action := A.action.toLinearMap

/-- Evaluation of the underlying action agrees with the Lie representation. -/
@[simp] theorem action_apply (A : AmbientLieRepresentation k H M) (X : H) :
    A.toAmbientLinearRepresentation.action X = A.action X := rfl

/-- **Bracket formula for the ambient action — §3.**  This is the source's
identity `A([X,Y]) = [A(X),A(Y)]`. -/
theorem action_lie (A : AmbientLieRepresentation k H M) (X Y : H) :
    A.action ⁅X, Y⁆ = ⁅A.action X, A.action Y⁆ := by
  exact A.action.map_lie X Y

end AmbientLieRepresentation
end VasiuICM
