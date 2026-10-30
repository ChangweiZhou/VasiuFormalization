import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.Group.InjSurj

/-! Injective realization of a commutative monoid's group completion in a
commutative group. Cancellation is proved from the actual injective map. -/
noncomputable section
namespace VasiuICM
variable {M G : Type*} [CommMonoid M] [CommGroup G]

theorem groupCompletionLift_injective (f : M →* G) (hf : Function.Injective f) :
    Function.Injective (Algebra.GrothendieckGroup.lift f) := by
  letI : IsCancelMul M := hf.isCancelMul f f.map_mul
  change Function.Injective ((Localization.monoidOf (⊤ : Submonoid M)).lift
    (g := f) (fun _ => Group.isUnit _))
  apply (Submonoid.LocalizationMap.lift_injective_iff _ _).2
  intro x y
  constructor
  · intro h
    exact congrArg f (Algebra.GrothendieckGroup.of_injective h)
  · intro h
    exact congrArg Algebra.GrothendieckGroup.of (hf h)

end VasiuICM
#print axioms VasiuICM.groupCompletionLift_injective
