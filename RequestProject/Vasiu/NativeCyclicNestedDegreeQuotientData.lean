import RequestProject.Vasiu.NativeCyclicNestedDegreeNormalizedInput

/-! Actual same-direction second quotient and composite, after the new
classifier normalization. No comparison with degree e*d is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)

def cyclicNestedDegreeSecondFamily : OriginalMarkedFamily R :=
  nativeCyclicHigherMarkedFamily
    (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb)
    (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb)
    (cyclicNestedDegreeNative_basis R0 W e d N he hu A B hb)

def cyclicNestedDegreeSecondHom :
    (projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).overObj ⟶
      (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver.overObj :=
  nativeCyclicHigherMarkedHom
    (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb)
    (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb)
    (cyclicNestedDegreeNative_basis R0 W e d N he hu A B hb)

instance cyclicNestedDegreeSecondHom_isMonHom :
    IsMonHom (cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb) := by
  unfold cyclicNestedDegreeSecondHom
  infer_instance

def cyclicNestedDegreeCompositeHom :
    (projectiveCommGroupScheme W).overObj ⟶
      (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver.overObj :=
  nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb ≫
    (classifierNativeGroupIso R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)).hom.hom.hom ≫
    cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb

instance cyclicNestedDegreeCompositeHom_isMonHom :
    IsMonHom (cyclicNestedDegreeCompositeHom R0 W e d N he hd hu A B hb) := by
  unfold cyclicNestedDegreeCompositeHom
  infer_instance

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeCompositeHom
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeCompositeHom_isMonHom
