import RequestProject.Vasiu.NativeCyclicNestedDegreeQuotientData
import RequestProject.Vasiu.NativeCyclicNestedDegreeDirectInput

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

def cyclicNestedDegreeHigherFirst :=
  nativeCyclicHigherMarkedFirst (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb) d N hd (cyclicNestedDegreeNative_level_unit e d N hu) (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb) (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb) (cyclicNestedDegreeNative_basis R0 W e d N he hu A B hb)

def cyclicNestedDegreeDirectHigherFirst :=
  nativeCyclicHigherMarkedFirst W (e*d) N (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B (cyclicNestedDegree_product_basis W e d N A B hb)

theorem cyclicNestedDegreeHigher_lower_first :
    (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
      (cyclicNestedDegreeHigherFirst R0 W e d N he hd hu A B hb) = (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).first :=
  nativeCyclicHigherMarked_lower_first (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb) d N hd (cyclicNestedDegreeNative_level_unit e d N hu) (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb) (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb) (cyclicNestedDegreeNative_basis R0 W e d N he hu A B hb)

theorem cyclicNestedDegreeDirectHigher_lower_first :
    (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
      (cyclicNestedDegreeDirectHigherFirst W e d N he hd hu A B hb) = (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).first :=
  nativeCyclicHigherMarked_lower_first W (e*d) N (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B (cyclicNestedDegree_product_basis W e d N A B hb)

def cyclicNestedDegreeHigherSecond :=
  nativeCyclicHigherMarkedSecond (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb) d N hd (cyclicNestedDegreeNative_level_unit e d N hu) (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb) (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb) (cyclicNestedDegreeNative_basis R0 W e d N he hu A B hb)

def cyclicNestedDegreeDirectHigherSecond :=
  nativeCyclicHigherMarkedSecond W (e*d) N (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B (cyclicNestedDegree_product_basis W e d N A B hb)

theorem cyclicNestedDegreeHigher_lower_second :
    (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
      (cyclicNestedDegreeHigherSecond R0 W e d N he hd hu A B hb) = (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).second :=
  nativeCyclicHigherMarked_lower_second (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb) d N hd (cyclicNestedDegreeNative_level_unit e d N hu) (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb) (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb) (cyclicNestedDegreeNative_basis R0 W e d N he hu A B hb)

theorem cyclicNestedDegreeDirectHigher_lower_second :
    (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
      (cyclicNestedDegreeDirectHigherSecond W e d N he hd hu A B hb) = (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).second :=
  nativeCyclicHigherMarked_lower_second W (e*d) N (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B (cyclicNestedDegree_product_basis W e d N A B hb)

end VasiuICM.WeierstrassCubic
