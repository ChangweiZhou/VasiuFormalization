import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeDescent
import RequestProject.Vasiu.NativeCyclicMiddleMatrixSecondKernel

/-! Both actual source-generator translations fix the produced composite.
These are genuine native morphism equalities, not descent premises. -/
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

theorem cyclicMiddleMatrixCompositeHom_first_invariant :
    ((projectiveCommGroupScheme W).sectionTranslationIso
      (nativeCyclicHigherKernelFirst W (d*N) A)).hom ≫
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left =
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left := by
  have h := (projectiveCommGroupScheme W).sectionTranslation_comp_of_killed _
    (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) _
    (nativeCyclicHigherMarkedHom_first_killed W e (d*N) he hu A B hb)
  rw [cyclicMiddleMatrixCompositeHom_left, cyclicMiddleMatrixFirstHom_left]
  simp only [Category.assoc]
  rw [← Category.assoc, h]

theorem cyclicMiddleMatrixCompositeHom_second_invariant :
    ((projectiveCommGroupScheme W).sectionTranslationIso
      (cyclicMiddleMatrixSourceKernel W e d N A B C)).hom ≫
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left =
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left := by
  rw [cyclicMiddleMatrixCompositeHom_left, ← Category.assoc,
    cyclicMiddleMatrixFirstHom_translation, Category.assoc,
    cyclicMiddleMatrixSecondHom_generator_invariant]

theorem cyclicMiddleMatrixCompositeHom_epi :
    Epi (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left := by
  letI := cyclicMiddleMatrixFirstHom_epi R0 W e d N he hu A B hb C
  letI := cyclicMiddleMatrixSecondHom_epi R0 W e d N he hd hu A B hb C
  rw [cyclicMiddleMatrixCompositeHom_left]
  infer_instance

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_first_invariant
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_second_invariant
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_epi
