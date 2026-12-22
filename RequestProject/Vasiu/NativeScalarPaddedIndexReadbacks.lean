import RequestProject.Vasiu.NativeFullBasisIndexHom
import RequestProject.Vasiu.NativeScalarPaddedMiddleDescent

/-! Literal finite coefficient readbacks for all four scalar-padded
source generators, on the SAME original full upper basis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N b : ℕ) [NeZero e] [NeZero d] [NeZero N] [NeZero b] (he : 2≤e)
local notation "L" => e*(3*(d*N))
local notation "M" => e*(3*(d*N))*(b*b)
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hAB : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))*(b*b)) (𝟙 _) A B)
local notation "G" => projectiveCommGroupScheme W

include he in
theorem nativeScalarPadded_upper_bound : 2≤M :=
  (nativeScalarPaddedMiddle_level_bound e d N he).trans
    (Nat.le_mul_of_pos_right L (Nat.mul_pos (NeZero.pos b) (NeZero.pos b)))
local notation "hM" => nativeScalarPadded_upper_bound e d N b he

def nativeScalarPaddedSourceIndexHom := nativeFullBasisIndexHom W M hM A B hAB
local notation "F" => nativeScalarPaddedSourceIndexHom W e d N b he A B hAB

theorem nativeScalarPaddedSourceIndexHom_torsion_first :
    F (Multiplicative.ofAdd (((L*b:ℕ):ZMod M),0)) =
      schemeHomOverToOverHom ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) A) := by
  have hh := nativeFullBasisIndexHom_nat_pair W M hM A B hAB (L*b) 0
  simpa only [Nat.cast_zero,pow_zero,mul_one,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul] using! hh

theorem nativeScalarPaddedSourceIndexHom_torsion_second :
    F (Multiplicative.ofAdd (0,((L*b:ℕ):ZMod M))) =
      schemeHomOverToOverHom ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) B) := by
  have hh := nativeFullBasisIndexHom_nat_pair W M hM A B hAB 0 (L*b)
  simpa only [Nat.cast_zero,pow_zero,one_mul,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul] using! hh

theorem nativeScalarPaddedSourceIndexHom_first :
    F (Multiplicative.ofAdd (((b*(3*(d*N)):ℕ):ZMod M),0)) =
      schemeHomOverToOverHom ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
        (nativeCyclicHigherKernelFirst W (d*N) A)) := by
  have hh := nativeFullBasisIndexHom_nat_pair W M hM A B hAB (b*(3*(d*N))) 0
  simp only [Nat.cast_zero,pow_zero,mul_one] at hh
  rw [show F = nativeFullBasisIndexHom W M hM A B hAB from rfl,hh]
  simp only [nativeCyclicHigherKernelFirst,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,← pow_mul]
  congr 1
  ring

theorem nativeScalarPaddedSourceIndexHom_second
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N)))) :
    F (Multiplicative.ofAdd (((b*3*N*(C.val 0 0).val:ℕ):ZMod M),
      ((b*3*N*e*(C.val 1 0).val:ℕ):ZMod M))) =
      schemeHomOverToOverHom ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
        (cyclicMiddleMatrixSourceKernel W e d N A B C)) := by
  rw [show F = nativeFullBasisIndexHom W M hM A B hAB from rfl,
    nativeFullBasisIndexHom_nat_pair]
  simp only [cyclicMiddleMatrixSourceKernel,cyclicMiddleMatrixSourceLift,
    CommGroupSchemeOver.matrixFirstSection,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,
    CommGroupSchemeOver.toAnthropicRelativeGroupLaw_linComb,mul_pow,← pow_mul]
  congr 1 <;> congr 1 <;> ring

theorem nativeScalarPaddedSourceIndexHom_span_first :
    F (Multiplicative.ofAdd (((b*3*N:ℕ):ZMod M)*d,0)) =
      schemeHomOverToOverHom ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
        (nativeCyclicHigherKernelFirst W (d*N) A)) := by
  have hz : ((((b*3*N:ℕ):ZMod M)*d),(0:ZMod M)) =
      (((b*(3*(d*N)):ℕ):ZMod M),0) := by
    ext <;> simp only [Nat.cast_mul] <;> ring
  rw [hz]
  exact nativeScalarPaddedSourceIndexHom_first W e d N b he A B hAB

theorem nativeScalarPaddedSourceIndexHom_span_second :
    F (Multiplicative.ofAdd (0,((b*3*N:ℕ):ZMod M)*e*d)) =
      schemeHomOverToOverHom ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) B) := by
  have hz : ((0:ZMod M),((b*3*N:ℕ):ZMod M)*e*d) =
      (0,((L*b:ℕ):ZMod M)) := by
    ext <;> simp only [Nat.cast_mul] <;> ring
  rw [hz]
  exact nativeScalarPaddedSourceIndexHom_torsion_second W e d N b he A B hAB

theorem nativeScalarPaddedSourceIndexHom_span_third
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N)))) :
    F (Multiplicative.ofAdd (((b*3*N:ℕ):ZMod M)*(((C.val 0 0).val:ℤ):ZMod M),
      ((b*3*N:ℕ):ZMod M)*e*(((C.val 1 0).val:ℤ):ZMod M))) =
      schemeHomOverToOverHom ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
        (cyclicMiddleMatrixSourceKernel W e d N A B C)) := by
  simpa only [Nat.cast_mul,Int.cast_natCast] using!
    nativeScalarPaddedSourceIndexHom_second W e d N b he A B hAB C

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedSourceIndexHom_torsion_first
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedSourceIndexHom_torsion_second
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedSourceIndexHom_first
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedSourceIndexHom_second
