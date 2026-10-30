import RequestProject.Vasiu.NativeCyclicMiddleMatrixQuotientData

/-! Ordered higher marking of the actual second quotient after an arbitrary
middle matrix and its NEW classifier normalization. The full 3N basis and
its lowering to the same family's full-three marking are produced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

def cyclicMiddleMatrixHigherFirst :=
  nativeCyclicHigherMarkedFirst
    (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

def cyclicMiddleMatrixHigherSecond :=
  nativeCyclicHigherMarkedSecond
    (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

theorem cyclicMiddleMatrixHigher_basis :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.toCommGroupSchemeOver.IsDrinfeldBasisOver
      (3*N) (𝟙 _) (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C)
      (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C) :=
  nativeCyclicHigherMarked_basis
    (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

theorem cyclicMiddleMatrixHigher_lower_first :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C) =
      (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).first :=
  nativeCyclicHigherMarked_lower_first
    (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

theorem cyclicMiddleMatrixHigher_lower_second :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C) =
      (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).second :=
  nativeCyclicHigherMarked_lower_second
    (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigher_basis
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigher_lower_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigher_lower_second
