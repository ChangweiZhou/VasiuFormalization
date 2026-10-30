import RequestProject.Vasiu.NativeCyclicComplementaryQuotientData

/-! Literal higher ordered markings on the final swapped second quotient. -/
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

def cyclicComplementaryHigherFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.hom :=
  nativeCyclicHigherMarkedSecond (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)

def cyclicComplementaryHigherSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.hom :=
  nativeCyclicHigherMarkedFirst (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)

theorem cyclicComplementaryHigher_basis :
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver.IsDrinfeldBasisOver
      (3*N) (𝟙 _) (cyclicComplementaryHigherFirst R0 W d N hd hu A B hb)
      (cyclicComplementaryHigherSecond R0 W d N hd hu A B hb) :=
  (nativeCyclicHigherMarked_basis (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)).swap
      (cyclicComplementarySecondFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver

theorem cyclicComplementaryHigher_lower_first :
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (cyclicComplementaryHigherFirst R0 W d N hd hu A B hb) =
      (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).first :=
  nativeCyclicHigherMarked_lower_second (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)

theorem cyclicComplementaryHigher_lower_second :
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (cyclicComplementaryHigherSecond R0 W d N hd hu A B hb) =
      (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).second :=
  nativeCyclicHigherMarked_lower_first (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryHigher_basis
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryHigher_lower_first
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryHigher_lower_second
