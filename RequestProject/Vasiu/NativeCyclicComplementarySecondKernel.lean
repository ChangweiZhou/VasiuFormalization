import RequestProject.Vasiu.NativeCyclicComplementaryQuotientData
import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel

/-! Opaque kernel equation for the literal second quotient map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementarySecondHom_first_killed :
    schemeHomOverToOverHom
      (nativeCyclicHigherKernelFirst (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) N
        (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)) ≫
      cyclicComplementarySecondHom R0 W d N hd hu A B hb = 1 :=
  nativeCyclicHigherMarkedHom_first_killed
    (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementarySecondHom_first_killed
