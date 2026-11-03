import RequestProject.Reuse.TwoOpenPatchRecoverY
import Mathlib.RingTheory.Regular.IsSMulRegular

noncomputable section
namespace VasiuICM
open TensorProduct
open scoped Pointwise
variable {A : Type*} [CommRing A] (x y : A)
local instance patchIsoRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchIsoLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance patchIsoRightTower : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance patchIsoLeftTower : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))

noncomputable def twoOpenPatchIsoX :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    (Localization.Away x ⊗[A] twoOpenPatchModule x y Px Py e) ≃ₗ[Localization.Away x] Px := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := twoOpenPatchFst_isLocalizedModule x y Px Py e
  exact (IsLocalizedModule.isBaseChange (Submonoid.powers x) (Localization.Away x)
    (twoOpenPatchFst x y Px Py e)).equiv

theorem twoOpenPatchIsoX_tmul :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ (r : Localization.Away x) (z : twoOpenPatchModule x y Px Py e),
      twoOpenPatchIsoX x y Px Py e (r ⊗ₜ[A] z) = r • z.val.1 := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  intro r z
  rfl

theorem twoOpenPatchIsoX_symm_projection :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ z : twoOpenPatchModule x y Px Py e,
      (twoOpenPatchIsoX x y Px Py e).symm z.val.1 = 1 ⊗ₜ[A] z := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  intro z
  apply (twoOpenPatchIsoX x y Px Py e).injective
  simp only [LinearEquiv.apply_symm_apply, twoOpenPatchIsoX_tmul, one_smul]

noncomputable def twoOpenPatchIsoY :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    (Localization.Away y ⊗[A] twoOpenPatchModule x y Px Py e) ≃ₗ[Localization.Away y] Py := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := twoOpenPatchSnd_isLocalizedModule x y Px Py e
  exact (IsLocalizedModule.isBaseChange (Submonoid.powers y) (Localization.Away y)
    (twoOpenPatchSnd x y Px Py e)).equiv

theorem twoOpenPatchIsoY_tmul :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ (r : Localization.Away y) (z : twoOpenPatchModule x y Px Py e),
      twoOpenPatchIsoY x y Px Py e (r ⊗ₜ[A] z) = r • z.val.2 := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  intro r z
  rfl

theorem twoOpenPatchIsoY_symm_projection :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ z : twoOpenPatchModule x y Px Py e,
      (twoOpenPatchIsoY x y Px Py e).symm z.val.2 = 1 ⊗ₜ[A] z := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  intro z
  apply (twoOpenPatchIsoY x y Px Py e).injective
  simp only [LinearEquiv.apply_symm_apply, twoOpenPatchIsoY_tmul, one_smul]

theorem twoOpenPatchIso_overlap_readback :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∀ (r : Localization.Away (x*y)) (z : twoOpenPatchModule x y Px Py e),
      e (r ⊗ₜ[Localization.Away x] (twoOpenPatchIsoX x y Px Py e (1 ⊗ₜ[A] z))) =
        r ⊗ₜ[Localization.Away y] (twoOpenPatchIsoY x y Px Py e (1 ⊗ₜ[A] z)) := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  intro r z
  simp only [twoOpenPatchIsoX_tmul, twoOpenPatchIsoY_tmul, one_smul]
  have hz := z.property
  calc
    e (r ⊗ₜ[Localization.Away x] z.val.1) =
        e (r • (1 ⊗ₜ[Localization.Away x] z.val.1)) := by rw [smul_tmul']; simp
    _ = r • e (1 ⊗ₜ[Localization.Away x] z.val.1) := e.map_smul r _
    _ = r • (1 ⊗ₜ[Localization.Away y] z.val.2) := congrArg (fun t => r • t) hz
    _ = r ⊗ₜ[Localization.Away y] z.val.2 := by rw [smul_tmul']; simp

end VasiuICM
#print axioms VasiuICM.twoOpenPatchIsoX
#print axioms VasiuICM.twoOpenPatchIsoY
#print axioms VasiuICM.twoOpenPatchIsoX_tmul
#print axioms VasiuICM.twoOpenPatchIsoY_tmul
#print axioms VasiuICM.twoOpenPatchIsoX_symm_projection
#print axioms VasiuICM.twoOpenPatchIsoY_symm_projection
#print axioms VasiuICM.twoOpenPatchIso_overlap_readback
