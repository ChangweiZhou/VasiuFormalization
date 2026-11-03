import RequestProject.Reuse.TwoOpenPatchRecoverX
import Mathlib.RingTheory.Regular.IsSMulRegular

noncomputable section
namespace VasiuICM
open TensorProduct
open scoped Pointwise
variable {A : Type*} [CommRing A] (x y : A)
local instance patchRecoverXCheckRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchRecoverXCheckLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance patchRecoverXCheckRightTower : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance patchRecoverXCheckLeftTower : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))

example :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    IsLocalizedModule (Submonoid.powers x) (twoOpenPatchFst x y Px Py e) := twoOpenPatchFst_isLocalizedModule x y Px Py e
end VasiuICM
#print axioms VasiuICM.twoOpenPatchFst
#print axioms VasiuICM.twoOpenPatchSnd
#print axioms VasiuICM.twoOpenPatchFst_isLocalizedModule
