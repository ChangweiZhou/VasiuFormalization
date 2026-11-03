import RequestProject.Reuse.DoubleAwayLeftInjection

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

/-- Literal compatible pairs with the canonical restricted scalar actions. -/
def twoOpenPatchModule :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    Submodule A (Px × Py) := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact {

    carrier := {z | e (1 ⊗ₜ[Localization.Away x] z.1) = 1 ⊗ₜ[Localization.Away y] z.2}
    zero_mem' := by simp
    add_mem' := by
      intro u v hu hv
      change e (1 ⊗ₜ[Localization.Away x] (u.1 + v.1)) = 1 ⊗ₜ[Localization.Away y] (u.2 + v.2)
      change e (1 ⊗ₜ[Localization.Away x] u.1) = 1 ⊗ₜ[Localization.Away y] u.2 at hu
      change e (1 ⊗ₜ[Localization.Away x] v.1) = 1 ⊗ₜ[Localization.Away y] v.2 at hv
      simp only [tmul_add, map_add, hu, hv]
    smul_mem' := by
      intro a z hz
      change e (1 ⊗ₜ[Localization.Away x] (a • z.1)) = 1 ⊗ₜ[Localization.Away y] (a • z.2)
      rw [tmul_smul, tmul_smul]
      exact (e.toLinearMap.map_smul_of_tower a _).trans (congrArg (fun z => a • z) hz)
  }

/-- No finite generation of the compatibility module is assumed. -/
theorem twoOpenPatchModule_fst_injective
    (hx : IsSMulRegular A x) [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    Function.Injective (fun z : twoOpenPatchModule x y Px Py e => z.val.1) := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  intro u v huv
  apply Subtype.ext
  apply Prod.ext huv
  apply awayLeft_tensor_injective x y hx Py
  exact u.property.symm.trans ((congrArg (fun z => e (1 ⊗ₜ[Localization.Away x] z)) huv).trans v.property)

end VasiuICM
#print axioms VasiuICM.twoOpenPatchModule
#print axioms VasiuICM.twoOpenPatchModule_fst_injective
