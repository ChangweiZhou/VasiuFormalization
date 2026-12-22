import RequestProject.Reuse.TwoOpenPatchModule
import Mathlib.RingTheory.Regular.IsSMulRegular

noncomputable section
namespace VasiuICM
open TensorProduct
open scoped Pointwise
variable {A : Type*} [CommRing A] (x y : A)
local instance patchRecoverXRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchRecoverXLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance patchRecoverXRightTower : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance patchRecoverXLeftTower : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))

def twoOpenPatchFst :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    twoOpenPatchModule x y Px Py e →ₗ[A] Px := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  exact (LinearMap.fst A Px Py).comp (twoOpenPatchModule x y Px Py e).subtype

def twoOpenPatchSnd :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    twoOpenPatchModule x y Px Py e →ₗ[A] Py := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  exact (LinearMap.snd A Px Py).comp (twoOpenPatchModule x y Px Py e).subtype

theorem twoOpenPatchFst_isLocalizedModule :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    IsLocalizedModule (Submonoid.powers x) (twoOpenPatchFst x y Px Py e) := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := doubleAwayLeft_isLocalization x y
  let iy := TensorProduct.mk (Localization.Away y) (Localization.Away (x*y)) Py 1
  let E := twoOpenPatchModule x y Px Py e
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · intro s
    obtain ⟨n,hn⟩ := s.property
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun u : Px => (s : A) • u)
    rw [← hn]
    change Function.Bijective (fun u : Px => algebraMap A (Localization.Away x) (x^n) • u)
    simpa only [map_pow] using! (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away x) x n).smul_bijective (β := Px)
  · intro u
    obtain ⟨⟨v,s⟩,hs⟩ := IsLocalizedModule.surj
      (Submonoid.powers (algebraMap A (Localization.Away y) x)) iy
      (e (1 ⊗ₜ[Localization.Away x] u))
    obtain ⟨n,hn⟩ := s.property
    have hs' : (x^n) • e (1 ⊗ₜ[Localization.Away x] u) = iy v := by
      simpa only [Submonoid.smul_def, ← hn, ← map_pow, algebraMap_smul] using! hs
    have hc : e (1 ⊗ₜ[Localization.Away x] ((x^n) • u)) = iy v := by
      rw [tmul_smul]
      exact (e.toLinearMap.map_smul_of_tower (x^n) _).trans hs'
    exact ⟨(⟨((x^n) • u,v),hc⟩,⟨x^n,⟨n,rfl⟩⟩),rfl⟩
  · intro z w hzw
    have hz : z.val.1 = w.val.1 := hzw
    have he : iy z.val.2 = iy w.val.2 := z.property.symm.trans
      ((congrArg (fun u => e (1 ⊗ₜ[Localization.Away x] u)) hz).trans w.property)
    obtain ⟨s,hs⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (algebraMap A (Localization.Away y) x)) (f := iy) he
    obtain ⟨n,hn⟩ := s.property
    refine ⟨⟨x^n,⟨n,rfl⟩⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun u : Px => (x^n) • u) hz
    · simpa only [Submonoid.smul_def, ← hn, ← map_pow, algebraMap_smul] using! hs

end VasiuICM
#print axioms VasiuICM.twoOpenPatchFst
#print axioms VasiuICM.twoOpenPatchSnd
#print axioms VasiuICM.twoOpenPatchFst_isLocalizedModule
