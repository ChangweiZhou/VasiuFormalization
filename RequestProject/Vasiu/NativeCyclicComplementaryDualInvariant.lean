import RequestProject.Vasiu.NativeCyclicComplementaryDualKernel
import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant

/-! Actual transported dual invariance under the literal second generator. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementaryNativeDual_generator_invariant :
    ((projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).sectionTranslationIso
      (nativeCyclicHigherKernelFirst (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) N
        (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb))).hom ≫
      (cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb).left =
      (cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb).left :=
  (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).sectionTranslation_comp_of_killed
    (projectiveCommGroupScheme W) (cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb) _
    (cyclicComplementaryNativeDual_first_killed R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryNativeDual_generator_invariant
