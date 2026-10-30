import RequestProject.Vasiu.NativeCyclicMiddleMatrixKernelScalar
import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel

/-! Literal scalar homogeneity of the two native source kernel generators. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N k : ℕ) [NeZero e] [NeZero d] [NeZero N]
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "G" => projectiveCommGroupScheme W

theorem nativeCyclicHigherKernelFirst_nsmul :
    nativeCyclicHigherKernelFirst W N ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k A) = (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k (nativeCyclicHigherKernelFirst W N A) := by
  apply (schemeHomOverEquivOverHom (𝟙 _) (G).hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [nativeCyclicHigherKernelFirst,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,← pow_mul]
  congr 1
  ring

theorem cyclicMiddleMatrixSourceKernel_nsmul :
    cyclicMiddleMatrixSourceKernel W e d N ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k A) ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k B) C =
      (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k (cyclicMiddleMatrixSourceKernel W e d N A B C) := by
  apply (schemeHomOverEquivOverHom (𝟙 _) (G).hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [cyclicMiddleMatrixSourceKernel,cyclicMiddleMatrixSourceLift,
    CommGroupSchemeOver.matrixFirstSection,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,
    CommGroupSchemeOver.toAnthropicRelativeGroupLaw_linComb,mul_pow,← pow_mul]
  congr 1 <;> congr 1 <;> ring

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherKernelFirst_nsmul
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceKernel_nsmul
