import RequestProject.Vasiu.TwoGeneratorQuotientCompositeDescent
import RequestProject.Vasiu.NativeCyclicMiddleMatrixFirstDescent
import RequestProject.Vasiu.NativeCyclicMiddleMatrixFirstGeometry
import RequestProject.Vasiu.NativeCyclicMiddleMatrixSecondDescent
import RequestProject.Vasiu.NativeCyclicMiddleMatrixFirstKernel

/-! Arbitrary-target descent through the ACTUAL two-step cyclic quotient
with arbitrary middle residual GL matrix. The only invariance hypotheses
are the two displayed translations on the ORIGINAL curve. All quotient
geometry, second-kernel alignment and descent stages are produced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

 theorem cyclicMiddleMatrixCompositeHom_left :
    (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left =
      (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left ≫
      (cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C).left := by
  unfold cyclicMiddleMatrixCompositeHom cyclicMiddleMatrixFirstHom
  simp only [Over.comp_left, Category.assoc]

 theorem cyclicMiddleMatrixCompositeHom_generator_descent {Z : Scheme}
    (f : projectiveScheme W ⟶ Z)
    (hfirst : ((projectiveCommGroupScheme W).sectionTranslationIso
      (nativeCyclicHigherKernelFirst W (d*N) A)).hom ≫ f = f)
    (hsecond : ((projectiveCommGroupScheme W).sectionTranslationIso
      (cyclicMiddleMatrixSourceKernel W e d N A B C)).hom ≫ f = f) :
    ∃! g : (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ⟶ Z,
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left ≫ g = f := by
  letI : Epi (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left :=
    cyclicMiddleMatrixFirstHom_epi R0 W e d N he hu A B hb C
  rw [cyclicMiddleMatrixCompositeHom_left]
  exact twoGeneratorQuotient_composite_descent
    (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left
    (cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C).left
    ((projectiveCommGroupScheme W).sectionTranslationIso
      (nativeCyclicHigherKernelFirst W (d*N) A)).hom
    ((projectiveCommGroupScheme W).sectionTranslationIso
      (cyclicMiddleMatrixSourceKernel W e d N A B C)).hom
    ((projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).sectionTranslationIso
      (nativeCyclicHigherKernelFirst (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) N
        (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C))).hom
    (fun f hf => cyclicMiddleMatrixFirstHom_generator_descent R0 W e d N he hu A B hb C f hf)
    (fun f hf => cyclicMiddleMatrixSecondHom_generator_descent R0 W e d N he hd hu A B hb C f hf)
    (cyclicMiddleMatrixFirstHom_translation R0 W e d N he hu A B hb C)
    f hfirst hsecond

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_left
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_generator_descent
