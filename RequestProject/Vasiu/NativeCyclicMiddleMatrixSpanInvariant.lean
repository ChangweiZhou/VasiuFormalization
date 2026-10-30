import RequestProject.Vasiu.NativeTranslationIndexInvariantSubgroup
import RequestProject.Vasiu.NativeCyclicMiddleMatrixCoefficientReadbacks
import RequestProject.Vasiu.MiddleCyclicCoefficientSpanLiftIndependence
import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeInvariants

/-! Actual finite coefficient-subgroup membership implies translation
invariance on the ORIGINAL native curve. The coefficient hom and its two
kernel-generator readbacks are produced from the full original basis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

 theorem cyclicMiddleMatrix_translation_of_mem_coefficientSpan {Z : Scheme}
    (f : projectiveScheme W ⟶ Z)
    (hf : ((projectiveCommGroupScheme W).sectionTranslationIso
      (nativeCyclicHigherKernelFirst W (d*N) A)).hom ≫ f = f)
    (hs : ((projectiveCommGroupScheme W).sectionTranslationIso
      (cyclicMiddleMatrixSourceKernel W e d N A B C)).hom ≫ f = f)
    (z : ZMod (e*(3*(d*N))) × ZMod (e*(3*(d*N))))
    (hz : z ∈ middleMatrixKernelCoefficientSpan e d N C.val) :
    (GrpObj.mulRight (cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb
      (Multiplicative.ofAdd z))).hom.left ≫ f = f := by
  apply (projectiveCommGroupScheme W).native_translation_of_mem_twoGeneratorSpan f
    (cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb)
    (middleCyclicCoefficientFirst e (3*(d*N)))
    (middleCyclicCoefficientSecond e (3*(d*N)) (3*N) (C.val 0 0).val (C.val 1 0).val) z
  · exact (congrArg (fun a : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ (projectiveCommGroupScheme W).overObj =>
        (GrpObj.mulRight a).hom.left ≫ f)
      (cyclicMiddleMatrixSourceIndexHom_first W e d N he hu A B hb)).trans hf
  · exact (congrArg (fun a : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ (projectiveCommGroupScheme W).overObj =>
        (GrpObj.mulRight a).hom.left ≫ f)
      (cyclicMiddleMatrixSourceIndexHom_second W e d N he hu A B hb C)).trans hs
  · exact hz

 theorem cyclicMiddleMatrixCompositeHom_coefficientSpan_invariant
    (z : ZMod (e*(3*(d*N))) × ZMod (e*(3*(d*N))))
    (hz : z ∈ middleMatrixKernelCoefficientSpan e d N C.val) :
    (GrpObj.mulRight (cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb
      (Multiplicative.ofAdd z))).hom.left ≫
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left =
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left :=
  cyclicMiddleMatrix_translation_of_mem_coefficientSpan W e d N he hu A B hb C _
    (cyclicMiddleMatrixCompositeHom_first_invariant R0 W e d N he hd hu A B hb C)
    (cyclicMiddleMatrixCompositeHom_second_invariant R0 W e d N he hd hu A B hb C) z hz

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrix_translation_of_mem_coefficientSpan
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_coefficientSpan_invariant
