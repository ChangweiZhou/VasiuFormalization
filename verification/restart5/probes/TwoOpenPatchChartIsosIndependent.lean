import RequestProject.Reuse.TwoOpenPatchChartIsos
import Mathlib.RingTheory.Regular.IsSMulRegular

noncomputable section
namespace VasiuICM
open TensorProduct
open scoped Pointwise
variable {A : Type*} [CommRing A] (x y : A)
local instance patchIsoCheckRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchIsoCheckLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance patchIsoCheckRightTower : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance patchIsoCheckLeftTower : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))

example :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ (r : Localization.Away x) (z : twoOpenPatchModule x y Px Py e),
      twoOpenPatchIsoX x y Px Py e (r ⊗ₜ[A] z) = r • z.val.1 := twoOpenPatchIsoX_tmul x y Px Py e

example :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ (r : Localization.Away y) (z : twoOpenPatchModule x y Px Py e),
      twoOpenPatchIsoY x y Px Py e (r ⊗ₜ[A] z) = r • z.val.2 := twoOpenPatchIsoY_tmul x y Px Py e

example :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ z : twoOpenPatchModule x y Px Py e,
      (twoOpenPatchIsoX x y Px Py e).symm z.val.1 = 1 ⊗ₜ[A] z := twoOpenPatchIsoX_symm_projection x y Px Py e

example :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ z : twoOpenPatchModule x y Px Py e,
      (twoOpenPatchIsoY x y Px Py e).symm z.val.2 = 1 ⊗ₜ[A] z := twoOpenPatchIsoY_symm_projection x y Px Py e

example :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ (r : Localization.Away (x*y)) (z : twoOpenPatchModule x y Px Py e),
      e (r ⊗ₜ[Localization.Away x] (twoOpenPatchIsoX x y Px Py e (1 ⊗ₜ[A] z))) =
        r ⊗ₜ[Localization.Away y] (twoOpenPatchIsoY x y Px Py e (1 ⊗ₜ[A] z)) := twoOpenPatchIso_overlap_readback x y Px Py e

end VasiuICM
#print axioms VasiuICM.twoOpenPatchIsoX
#print axioms VasiuICM.twoOpenPatchIsoY
#print axioms VasiuICM.twoOpenPatchIsoX_tmul
#print axioms VasiuICM.twoOpenPatchIsoY_tmul
#print axioms VasiuICM.twoOpenPatchIsoX_symm_projection
#print axioms VasiuICM.twoOpenPatchIsoY_symm_projection
#print axioms VasiuICM.twoOpenPatchIso_overlap_readback
