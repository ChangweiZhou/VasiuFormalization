import RequestProject.Vasiu.NativeCyclicMiddleMatrixFirstHom
import RequestProject.Vasiu.NativeCyclicMiddleMatrixKernelOverHom
import RequestProject.Vasiu.NativeSectionTranslationGroupHomNaturality

/-! The explicit original source lift maps to the actual second-quotient
kernel generator under the normalized first map. Hence translations intertwine. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "V" => cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C
local notation "P" => cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C
local notation "q" => cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C

theorem cyclicMiddleMatrixFirstHom_kernel :
    schemeHomOverToOverHom (cyclicMiddleMatrixSourceKernel W e d N A B C) ≫ q =
      schemeHomOverToOverHom (nativeCyclicHigherKernelFirst V N P) := by
  unfold cyclicMiddleMatrixFirstHom
  rw [← Category.assoc]
  exact (cyclicMiddleMatrixNativeFirst_kernel_overHom R0 W e d N he hu A B hb C).symm

theorem cyclicMiddleMatrixFirstHom_translation :
    ((projectiveCommGroupScheme W).sectionTranslationIso (cyclicMiddleMatrixSourceKernel W e d N A B C)).hom ≫
      (q).left = (q).left ≫
        ((projectiveCommGroupScheme V).sectionTranslationIso (nativeCyclicHigherKernelFirst V N P)).hom :=
  (projectiveCommGroupScheme W).sectionTranslation_comp_hom (projectiveCommGroupScheme V) q _ _
    (cyclicMiddleMatrixFirstHom_kernel R0 W e d N he hu A B hb C)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixFirstHom_kernel
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixFirstHom_translation
