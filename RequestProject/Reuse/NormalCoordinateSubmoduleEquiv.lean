import RequestProject.Reuse.IdealNormalCoordinatePreimage
import Mathlib.Algebra.Module.Submodule.Equiv

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  (I : Ideal A) (l t : Type*)
local notation "C" => ((l → A) × (t → A))
local notation "Q0" => LinearMap.range (idealNormalInclusion A I l t)
variable (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))

def normalCoordinateSubmoduleEquiv : Q0 ≃ₗ[A] Q :=
  (LinearEquiv.ofEq Q0 (Q.comap e.toLinearMap) hQ.symm).trans (e.ofSubmodule' Q)

theorem normalCoordinateSubmoduleEquiv_coe (q : Q0) :
    (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q : P) = e (q : C) := rfl

theorem normalCoordinateSubmoduleEquiv_scalar_coe (a : I) (v : C) :
    (normalCoordinateSubmoduleEquiv A P I l t Q e hQ
      (idealNormalSubmoduleScalarElement A I l t a v) : P) = (a:A) • e v := by
  change e ((a:A) • v) = (a:A) • e v
  exact e.map_smul _ _

include e hQ

theorem normalCoordinate_ideal_smul_mem (a : I) (v : P) : (a:A) • v ∈ Q := by
  have h := (normalCoordinateSubmoduleEquiv A P I l t Q e hQ
    (idealNormalSubmoduleScalarElement A I l t a (e.symm v))).property
  rw [normalCoordinateSubmoduleEquiv_scalar_coe, e.apply_symm_apply] at h
  exact h

end VasiuICM
