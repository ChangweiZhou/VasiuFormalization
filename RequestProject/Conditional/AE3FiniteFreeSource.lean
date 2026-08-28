import RequestProject.Conditional.AE3PiLocalizedGroup
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Basis-independent entry to the represented AE.3 source

The represented coordinate model of `GL(M₀)` needs an index set internally,
but a finite free module does not need to carry a caller-selected basis.  This
module uses Mathlib's canonical noncomputable `Module.Free.chooseBasis` once
and packages the result as the existing `FreeSourceData`.

This removes the chosen-basis field from the source boundary.  It does not
assert that the resulting coordinate presentation is definitionally invariant
under every basis; consumers use the represented affine group and the existing
point equivalence with the intrinsic general linear group of `M₀[1/π]`.
-/

namespace VasiuICM

universe u

open scoped PiLocalizationBase
open PiLocalizationBase

namespace PiLocalizedAE3Group

variable (O : Type u) [CommRing O] (π : O)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable [Module.Free R₀ M₀] [Module.Finite R₀ M₀]

/-- The internally chosen finite coordinate index of the finite free module. -/
abbrev FiniteFreeIndex := Module.Free.ChooseBasisIndex R₀ M₀

noncomputable local instance : Fintype (FiniteFreeIndex R₀ M₀) :=
  Module.Free.ChooseBasisIndex.fintype R₀ M₀

noncomputable local instance : DecidableEq (FiniteFreeIndex R₀ M₀) :=
  Classical.decEq _

/-- The represented general-linear ambient obtained internally from finite
freeness, with no basis argument in its public type. -/
noncomputable def finiteFreeAmbient0 :
    AffineGroupHopf (R0PiLocalization O π R₀) :=
  GeneralLinearCoordinate.affineGroup (FiniteFreeIndex R₀ M₀)
    (R0PiLocalization O π R₀)

/-- Basis-independent source input for the represented AE.3 path.

The geometric subgroup and projector remain genuine source data.  Only the
coordinate basis has disappeared: it is constructed by `chooseBasis` in
`toFreeSourceData`. -/
structure FiniteFreeSourceData where
  H0Prime : (finiteFreeAmbient0 O π R₀ M₀).ClosedSubgroup
  projector0 : Module.End R₀ (Module.End R₀ M₀)
  projector0_idempotent : projector0 * projector0 = projector0

namespace FiniteFreeSourceData

variable (D : FiniteFreeSourceData O π R₀ M₀)

/-- Install Mathlib's internally chosen basis and enter the existing fully
represented source path. -/
noncomputable def toFreeSourceData : FreeSourceData O π R₀ M₀ where
  Index := FiniteFreeIndex R₀ M₀
  basis0 := Module.Free.chooseBasis R₀ M₀
  H0Prime := D.H0Prime
  projector0 := D.projector0
  projector0_idempotent := D.projector0_idempotent

@[simp]
theorem toFreeSourceData_H0Prime : D.toFreeSourceData.H0Prime = D.H0Prime := rfl

@[simp]
theorem toFreeSourceData_projector0 : D.toFreeSourceData.projector0 = D.projector0 := rfl

/-- The installed basis is precisely Mathlib's internally chosen basis, not a
second caller-selected coordinate choice. -/
@[simp]
theorem toFreeSourceData_basis0 :
    D.toFreeSourceData.basis0 = Module.Free.chooseBasis R₀ M₀ :=
  rfl

/-- The intrinsic point group of the localized finite free module is available
through the existing represented-coordinate comparison. -/
noncomputable def ambientBasePointsEquiv :
    D.toFreeSourceData.toSourceData.Ambient0.Points
        (R0PiLocalization O π R₀) ≃
      LinearMap.GeneralLinearGroup (R0PiLocalization O π R₀)
        (M0Pi O π R₀ M₀) :=
  D.toFreeSourceData.ambientBasePointsEquiv

end FiniteFreeSourceData

end PiLocalizedAE3Group

end VasiuICM
