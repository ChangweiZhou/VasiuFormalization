import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-! # Actual cokernel coordinates for a map into a framed module

If a map from the ring into a free rank-one module sends one to t times
its frame, its evaluated cokernel is canonically the quotient by (t).
The representative a times the frame maps to the residue class of a.
-/

noncomputable section
universe u v

namespace VasiuICM

variable {C : Type u} [CommRing C] {M : Type v} [AddCommGroup M] [Module C M]

/-- A linear map out of the ring is multiplication by its value at one. -/
theorem linearMap_eq_toSpanSingleton (φ : C →ₗ[C] M) :
    φ = LinearMap.toSpanSingleton C M (φ 1) := by
  apply LinearMap.ext
  intro a
  change φ a = a • φ 1
  simpa only [smul_eq_mul, mul_one] using! φ.map_smul a (1 : C)

/-- Frame coordinates carry the actual image to the principal ideal of
the literal coefficient of the image of one. -/
theorem frameCoordinates_map_range (e : C ≃ₗ[C] M)
    (φ : C →ₗ[C] M) (t : C) (h : φ 1 = e t) :
    (LinearMap.range φ).map e.symm.toLinearMap = Ideal.span {t} := by
  rw [linearMap_eq_toSpanSingleton φ, h, LinearMap.range_toSpanSingleton,
    Submodule.map_span]
  simp only [Set.image_singleton, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Ideal.submodule_span_eq]

/-- The evaluated cokernel is the quotient by the frame coefficient. -/
def frameCokernelEquiv (e : C ≃ₗ[C] M)
    (φ : C →ₗ[C] M) (t : C) (h : φ 1 = e t) :
    (M ⧸ LinearMap.range φ) ≃ₗ[C] C ⧸ Ideal.span {t} :=
  Submodule.Quotient.equiv (LinearMap.range φ) (Ideal.span {t}) e.symm
    (frameCoordinates_map_range e φ t h)

/-- A frame multiple has its actual scalar coefficient as quotient coordinate. -/
theorem frameCokernelEquiv_mk_frame (e : C ≃ₗ[C] M)
    (φ : C →ₗ[C] M) (t : C) (h : φ 1 = e t) (a : C) :
    frameCokernelEquiv e φ t h (Submodule.Quotient.mk (e a)) =
      Ideal.Quotient.mk (Ideal.span {t}) a := by
  change Submodule.Quotient.mk (e.symm (e a)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end VasiuICM

#print axioms VasiuICM.frameCoordinates_map_range
#print axioms VasiuICM.frameCokernelEquiv
#print axioms VasiuICM.frameCokernelEquiv_mk_frame
