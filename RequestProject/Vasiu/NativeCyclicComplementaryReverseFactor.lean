import RequestProject.Vasiu.NativeCyclicComplementaryDualInvariant
import RequestProject.Vasiu.NativeCyclicComplementarySecondDescent
import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent

/-! The actual first dual descends through the actual complementary second
quotient; only the already produced kernel equality is used. -/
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

theorem cyclicComplementary_existsUnique_reverseFactor :
    ∃! r : (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.carrier ⟶ projectiveScheme W,
      (cyclicComplementarySecondHom R0 W d N hd hu A B hb).left ≫ r =
        (cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb).left :=
  cyclicComplementarySecondHom_generator_descent R0 W d N hd hu A B hb
    (cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb).left
    (cyclicComplementaryNativeDual_generator_invariant R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementary_existsUnique_reverseFactor
