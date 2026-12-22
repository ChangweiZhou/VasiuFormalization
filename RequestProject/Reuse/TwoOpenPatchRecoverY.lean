import RequestProject.Reuse.TwoOpenPatchRecoverX
import Mathlib.RingTheory.Regular.IsSMulRegular

noncomputable section
namespace VasiuICM
open TensorProduct
open scoped Pointwise
variable {A : Type*} [CommRing A] (x y : A)
local instance patchRecoverYRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchRecoverYLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance patchRecoverYRightTower : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance patchRecoverYLeftTower : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))

theorem twoOpenPatchSnd_isLocalizedModule :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    IsLocalizedModule (Submonoid.powers y) (twoOpenPatchSnd x y Px Py e) := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := doubleAwayRight_isLocalization x y
  let ix := TensorProduct.mk (Localization.Away x) (Localization.Away (x*y)) Px 1
  let E := twoOpenPatchModule x y Px Py e
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · intro s
    obtain ⟨n,hn⟩ := s.property
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun v : Py => (s : A) • v)
    rw [← hn]
    change Function.Bijective (fun v : Py => algebraMap A (Localization.Away y) (y^n) • v)
    simpa only [map_pow] using! (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away y) y n).smul_bijective (β := Py)
  · intro v
    obtain ⟨⟨u,s⟩,hs⟩ := IsLocalizedModule.surj
      (Submonoid.powers (algebraMap A (Localization.Away x) y)) ix
      (e.symm (1 ⊗ₜ[Localization.Away y] v))
    obtain ⟨n,hn⟩ := s.property
    have hs' : (y^n) • e.symm (1 ⊗ₜ[Localization.Away y] v) = ix u := by
      simpa only [Submonoid.smul_def, ← hn, ← map_pow, algebraMap_smul] using! hs
    have hc : e (ix u) = 1 ⊗ₜ[Localization.Away y] ((y^n) • v) := by
      rw [← hs', tmul_smul]
      exact (e.toLinearMap.map_smul_of_tower (y^n) _).trans (congrArg (fun z => (y^n) • z) (e.apply_symm_apply _))
    exact ⟨(⟨(u,(y^n) • v),hc⟩,⟨y^n,⟨n,rfl⟩⟩),rfl⟩
  · intro z w hzw
    have hz : z.val.2 = w.val.2 := hzw
    have he : ix z.val.1 = ix w.val.1 := e.injective (z.property.trans
      ((congrArg (fun v => 1 ⊗ₜ[Localization.Away y] v) hz).trans w.property.symm))
    obtain ⟨s,hs⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (algebraMap A (Localization.Away x) y)) (f := ix) he
    obtain ⟨n,hn⟩ := s.property
    refine ⟨⟨y^n,⟨n,rfl⟩⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · simpa only [Submonoid.smul_def, ← hn, ← map_pow, algebraMap_smul] using! hs
    · exact congrArg (fun v : Py => (y^n) • v) hz

end VasiuICM
#print axioms VasiuICM.twoOpenPatchSnd_isLocalizedModule
