import RequestProject.Reuse.TwoOpenPatchFree
noncomputable section
namespace VasiuICM
open TensorProduct
variable {A : Type*} [CommRing A] (x y : A)
local instance patchFreeCheckRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchFreeCheckLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance patchFreeCheckRightTower : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance patchFreeCheckLeftTower : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))


example [IsNoetherianRing A] [IsLocalRing A]
    (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y)
    (hm : IsLocalRing.maximalIdeal A = Ideal.span ({x,y} : Set A))
    [Module.Finite (Localization.Away x) Px] [Module.Projective (Localization.Away x) Px]
    [Module.Finite (Localization.Away y) Py] [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    Module.Free A (twoOpenPatchModule x y Px Py e) := twoOpenPatchModule_free x y Px Py e hx hy hm
end VasiuICM
#print axioms VasiuICM.twoOpenPatchModule_free
