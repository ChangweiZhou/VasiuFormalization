import RequestProject.Reuse.TwoOpenPatchCoordinates
import RequestProject.Reuse.RegularPairLinearEqualizer
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Noetherian.Basic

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


/-- Produce a finite free ambient module, not a free basis of the patch module. -/
theorem twoOpenPatchModule_exists_injective
    (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y)
    [Module.Finite (Localization.Away x) Px] [Module.Projective (Localization.Away x) Px]
    [Module.Finite (Localization.Away y) Py] [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∃ (n : ℕ) (l : twoOpenPatchModule x y Px Py e →ₗ[A] (Fin n → A)),
      Function.Injective l := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  letI : IsScalarTower A (Localization.Away x) Px := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower A (Localization.Away y) Py := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨n, _, j, _, hj, _⟩ := Module.Finite.exists_comp_eq_id_of_projective (Localization.Away x) Px
  letI : Module.FinitePresentation (Localization.Away y) Py :=
    Module.finitePresentation_of_projective (Localization.Away y) Py
  obtain ⟨N,h,hh⟩ := twoOpenPatchCoordinates_denominator x y Px Py e n j
  let E := twoOpenPatchModule x y Px Py e
  let px : E →ₗ[A] Px := (LinearMap.fst A Px Py).comp E.subtype
  let py : E →ₗ[A] Py := (LinearMap.snd A Px Py).comp E.subtype
  let f : E →ₗ[A] (Fin n → Localization.Away x) := (x^N) • ((j.restrictScalars A).comp px)
  let g : E →ₗ[A] (Fin n → Localization.Away y) := (h.restrictScalars A).comp py
  have hc (z : E) (k : Fin n) :
      IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y (f z k) =
      IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x*y)) y x (g z k) := by
    change IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y ((x^N) • j z.val.1 k) =
      IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x*y)) y x (h z.val.2 k)
    rw [Algebra.smul_def, map_mul, IsLocalization.Away.awayToAwayRight_eq, hh]
    congr 1
    change IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y (j z.val.1 k) =
      twoOpenPatchCoordinates x y Px n j (e.symm (1 ⊗ₜ[Localization.Away y] z.val.2)) k
    rw [← z.property, e.symm_apply_apply, twoOpenPatchCoordinates_tmul]
  obtain ⟨l,hl⟩ := regularPair_linear_equalizer x y hx hy n f g hc
  refine ⟨n,l,?_⟩
  intro u v huv
  apply twoOpenPatchModule_fst_injective x y Px Py e hx
  apply hj
  funext k
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away x) x N).mul_left_cancel
  have he : f u k = f v k := (hl u k).1.symm.trans
    ((congrArg (fun q : Fin n → A => algebraMap A (Localization.Away x) (q k)) huv).trans (hl v k).1)
  change (x^N) • j u.val.1 k = (x^N) • j v.val.1 k at he
  simpa only [Algebra.smul_def, map_pow] using! he

/-- Noetherianity turns the produced injection into finite generation. -/
theorem twoOpenPatchModule_finite [IsNoetherianRing A]
    (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y)
    [Module.Finite (Localization.Away x) Px] [Module.Projective (Localization.Away x) Px]
    [Module.Finite (Localization.Away y) Py] [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    Module.Finite A (twoOpenPatchModule x y Px Py e) := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  obtain ⟨n,l,hl⟩ := twoOpenPatchModule_exists_injective x y Px Py e hx hy
  exact Module.Finite.of_injective l hl

end VasiuICM
#print axioms VasiuICM.twoOpenPatchModule_exists_injective
#print axioms VasiuICM.twoOpenPatchModule_finite
