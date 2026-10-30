import RequestProject.Vasiu.NativeCyclicComplementaryNormalizedInput

/-! The actual complementary SECOND cyclic quotient, on the native model of
the NEW classifier of the first quotient with swapped markings. The final
swap restores ordered labels. No dual-isogeny identification is asserted yet. -/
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

def cyclicComplementarySecondFamily : OriginalMarkedFamily R :=
  nativeCyclicHigherMarkedFamily
    (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)

def cyclicComplementaryFinalFamily : OriginalMarkedFamily R :=
  (cyclicComplementarySecondFamily R0 W d N hd hu A B hb).swap

def cyclicComplementarySecondHom :
    (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).overObj ⟶
      (cyclicComplementarySecondFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver.overObj :=
  nativeCyclicHigherMarkedHom
    (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)

instance cyclicComplementarySecondHom_isMonHom :
    IsMonHom (cyclicComplementarySecondHom R0 W d N hd hu A B hb) := by
  unfold cyclicComplementarySecondHom
  infer_instance

def cyclicComplementaryCompositeHom :
    (projectiveCommGroupScheme W).overObj ⟶
      (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver.overObj :=
  nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb ≫
    (classifierNativeGroupIso R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)).hom.hom.hom ≫
    cyclicComplementarySecondHom R0 W d N hd hu A B hb

instance cyclicComplementaryCompositeHom_isMonHom :
    IsMonHom (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb) := by
  unfold cyclicComplementaryCompositeHom
  infer_instance

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryCompositeHom
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryCompositeHom_isMonHom
