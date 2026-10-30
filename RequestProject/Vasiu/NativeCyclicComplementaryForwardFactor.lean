import RequestProject.Vasiu.NativeCyclicComplementaryCompositeKernel
import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant
import RequestProject.Vasiu.NativeMultiplicationTwoGeneratorDescent

/-! The actual complementary double quotient factors uniquely through [d],
using its proved two-generator kernel and the original full-d basis. -/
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

theorem cyclicComplementary_existsUnique_forwardFactor :
    ∃! s : projectiveScheme W ⟶ (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.carrier,
      (projectiveCommGroupScheme W).mulByN d ≫ s =
        (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb).left := by
  let G := projectiveCommGroupScheme W
  let H := (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver
  let f := cyclicComplementaryCompositeHom R0 W d N hd hu A B hb
  exact nativeMultiplication_invariant_descent W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d (d*N) hu))
    (nativeCyclicHigherKernelFirst W (d*N) A) (nativeCyclicHigherKernelSecond W (d*N) B)
    (nativeCyclicHigherKernel_basis W d (d*N) hd hu A B hb) f.left
    (G.sectionTranslation_comp_of_killed H f _
      (cyclicComplementaryComposite_first_killed R0 W d N hd hu A B hb))
    (G.sectionTranslation_comp_of_killed H f _
      (cyclicComplementaryComposite_second_killed R0 W d N hd hu A B hb))

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementary_existsUnique_forwardFactor
