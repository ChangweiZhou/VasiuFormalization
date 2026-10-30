import RequestProject.Vasiu.ThreefoldCompositionReadback
import RequestProject.Vasiu.NativeCyclicComplementaryQuotientData
import RequestProject.Vasiu.NativeCyclicComplementaryKernelOverHom
import RequestProject.Vasiu.NativeCyclicComplementarySecondKernel
import RequestProject.Vasiu.OriginalMarkedClassifierNativeSectionHom

/-! The ACTUAL two-step composite kills BOTH original full-d generators.
The second equality uses the produced complementary kernel scalar readback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementaryComposite_first_killed :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W (d*N) A) ≫
      cyclicComplementaryCompositeHom R0 W d N hd hu A B hb = 1 := by
  unfold cyclicComplementaryCompositeHom
  rw [← Category.assoc,← Category.assoc,nativeCyclicHigherMarkedHom_first_killed]
  rw [MonObj.one_comp,MonObj.one_comp]

theorem cyclicComplementaryComposite_second_killed :
    schemeHomOverToOverHom (nativeCyclicHigherKernelSecond W (d*N) B) ≫
      cyclicComplementaryCompositeHom R0 W d N hd hu A B hb = 1 := by
  unfold cyclicComplementaryCompositeHom
  exact threefoldComposition_of_readbacks _ _ _ _ _ _
    (cyclicComplementaryNativeFirst_kernel_overHom R0 W d N hd hu A B hb).symm
    (cyclicComplementarySecondHom_first_killed R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComposite_first_killed
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComposite_second_killed
