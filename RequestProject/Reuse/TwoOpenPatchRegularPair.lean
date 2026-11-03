import RequestProject.Reuse.TwoOpenPatchModule
import Mathlib.RingTheory.Regular.IsSMulRegular

noncomputable section
namespace VasiuICM
open TensorProduct
open scoped Pointwise
variable {A : Type*} [CommRing A] (x y : A)
local instance patchRegRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchRegLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance patchRegRightTower : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance patchRegLeftTower : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))

theorem twoOpenPatchModule_first_regular
    (hx : IsSMulRegular A x) [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    IsSMulRegular (twoOpenPatchModule x y Px Py e) x := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  intro u v h
  apply twoOpenPatchModule_fst_injective x y Px Py e hx
  apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x).smul_bijective.injective
  exact congrArg (fun z : twoOpenPatchModule x y Px Py e => z.val.1) h

theorem twoOpenPatchModule_second_regular :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    IsSMulRegular (QuotSMulTop x (twoOpenPatchModule x y Px Py e)) y := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let E := twoOpenPatchModule x y Px Py e
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2
  intro a ha
  obtain ⟨b, _, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists (y • a) x (⊤ : Submodule A E)).mp ha
  have hxy : x • b = y • a := hb
  obtain ⟨cx, hcx⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x).smul_bijective.surjective a.val.1
  obtain ⟨cy, hcy⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y).smul_bijective.surjective b.val.2
  have hcx' : x • cx = a.val.1 := hcx
  have hcy' : y • cy = b.val.2 := hcy
  have hxa : x • cy = a.val.2 := by
    apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y).smul_bijective.injective
    change y • (x • cy) = y • a.val.2
    rw [smul_comm y x cy, hcy']
    exact congrArg (fun z : E => z.val.2) hxy
  have hc : e (1 ⊗ₜ[Localization.Away x] cx) = 1 ⊗ₜ[Localization.Away y] cy := by
    have hu : IsUnit (algebraMap A (Localization.Away (x*y)) x) := by
      rw [IsScalarTower.algebraMap_apply A (Localization.Away x) (Localization.Away (x*y))]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x).map _
    apply hu.smul_bijective.injective
    simp only [algebraMap_smul]
    calc
      x • e (1 ⊗ₜ[Localization.Away x] cx) = e (x • (1 ⊗ₜ[Localization.Away x] cx)) := (e.toLinearMap.map_smul_of_tower x _).symm
      _ = e (1 ⊗ₜ[Localization.Away x] (x • cx)) := by rw [tmul_smul]
      _ = 1 ⊗ₜ[Localization.Away y] a.val.2 := by rw [hcx']; exact a.property
      _ = 1 ⊗ₜ[Localization.Away y] (x • cy) := by rw [hxa]
      _ = x • (1 ⊗ₜ[Localization.Away y] cy) := by rw [tmul_smul]
  let c : E := ⟨(cx, cy), hc⟩
  apply (Submodule.mem_smul_pointwise_iff_exists a x (⊤ : Submodule A E)).2
  refine ⟨c, Submodule.mem_top, ?_⟩
  apply Subtype.ext
  exact Prod.ext hcx' hxa

end VasiuICM
#print axioms VasiuICM.twoOpenPatchModule_first_regular
#print axioms VasiuICM.twoOpenPatchModule_second_regular
