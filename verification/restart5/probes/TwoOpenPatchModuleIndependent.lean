import RequestProject.Reuse.TwoOpenPatchModule

noncomputable section
namespace VasiuICM
open TensorProduct
variable {A : Type*} [CommRing A] (x y : A)
local instance : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))

/-- No finite generation of the compatibility module is assumed. -/
theorem checked_twoOpenPatchModule_fst_injective
    (hx : IsSMulRegular A x) [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    Function.Injective (fun z : twoOpenPatchModule x y Px Py e => z.val.1) := by
  exact twoOpenPatchModule_fst_injective x y Px Py e hx

theorem checked_twoOpenPatchModule_membership (u : Px) (v : Py) :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    (u,v) ∈ twoOpenPatchModule x y Px Py e ↔
      e (1 ⊗ₜ[Localization.Away x] u) = 1 ⊗ₜ[Localization.Away y] v := by
  rfl

end VasiuICM
#print axioms VasiuICM.twoOpenPatchModule
#print axioms VasiuICM.twoOpenPatchModule_fst_injective
#print axioms VasiuICM.checked_twoOpenPatchModule_membership
#print axioms VasiuICM.checked_twoOpenPatchModule_fst_injective
