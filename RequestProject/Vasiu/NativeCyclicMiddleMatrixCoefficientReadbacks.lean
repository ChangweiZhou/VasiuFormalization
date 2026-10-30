import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel
import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceIndexHom
import RequestProject.Vasiu.MiddleCyclicCoefficientSpanLiftIndependence

/-! The two formal finite coefficient generators evaluate to the two ACTUAL
source translation generators of the produced middle-matrix composite. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)

theorem cyclicMiddleMatrixSourceIndexHom_first :
    cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb
      (Multiplicative.ofAdd (middleCyclicCoefficientFirst e (3*(d*N)))) =
      schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W (d*N) A) := by
  change cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb
    (Multiplicative.ofAdd (((3*(d*N) : ℕ) : ZMod (e*(3*(d*N)))), (0 : ZMod (e*(3*(d*N)))))) = _
  have h := cyclicMiddleMatrixSourceIndexHom_nat_pair W e d N he hu A B hb (3*(d*N)) 0
  simp only [Nat.cast_zero, pow_zero, mul_one] at h
  rw [h]
  simp only [nativeCyclicHigherKernelFirst,
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw_nsmul, ← pow_mul]
  congr 1
  ac_rfl

theorem cyclicMiddleMatrixSourceIndexHom_second
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N)))) :
    cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb
      (Multiplicative.ofAdd (middleCyclicCoefficientSecond e (3*(d*N)) (3*N)
        (C.val 0 0).val (C.val 1 0).val)) =
      schemeHomOverToOverHom (cyclicMiddleMatrixSourceKernel W e d N A B C) := by
  have hv : middleCyclicCoefficientSecond e (3*(d*N)) (3*N)
      (C.val 0 0).val (C.val 1 0).val =
      ((((3*N*(C.val 0 0).val : ℕ) : ZMod (e*(3*(d*N))))),
        (((3*N*e*(C.val 1 0).val : ℕ) : ZMod (e*(3*(d*N)))))) := by
    simp only [middleCyclicCoefficientSecond, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [hv, cyclicMiddleMatrixSourceIndexHom_nat_pair]
  simp only [cyclicMiddleMatrixSourceKernel, cyclicMiddleMatrixSourceLift,
    CommGroupSchemeOver.matrixFirstSection,
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw_nsmul,
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw_linComb,
    mul_pow, ← pow_mul]
  congr 1 <;> congr 1 <;> ring

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIndexHom_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIndexHom_second
