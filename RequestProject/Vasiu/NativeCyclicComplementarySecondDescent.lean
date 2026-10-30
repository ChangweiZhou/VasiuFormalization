import RequestProject.Vasiu.NativeCyclicComplementaryQuotientData
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent

/-! Opaque arbitrary-target descent for the literal second quotient. -/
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

theorem cyclicComplementarySecondHom_generator_descent {Z : Scheme}
    (f : projectiveScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) ⟶ Z)
    (hf : ((projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).sectionTranslationIso
      (nativeCyclicHigherKernelFirst (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) N
        (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb))).hom ≫ f = f) :
    ∃! r : (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.carrier ⟶ Z,
      (cyclicComplementarySecondHom R0 W d N hd hu A B hb).left ≫ r = f :=
  nativeCyclicHigherMarkedHom_generator_descent
    (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb) f hf

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementarySecondHom_generator_descent
