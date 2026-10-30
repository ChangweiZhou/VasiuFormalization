import RequestProject.Vasiu.NativeCyclicMiddleMatrixNormalizedInput

/-! Actual second quotient after an arbitrary middle residual GL re-marking
and its NEW classifier normalization. All input basis/unit witnesses are
produced. This does not assert a comparison with degree e*d or word independence. -/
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
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

def cyclicMiddleMatrixSecondFamily : OriginalMarkedFamily R :=
  nativeCyclicHigherMarkedFamily
    (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

def cyclicMiddleMatrixSecondHom :
    (projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).overObj ⟶
      (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.toCommGroupSchemeOver.overObj :=
  nativeCyclicHigherMarkedHom
    (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu)
    (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

instance cyclicMiddleMatrixSecondHom_isMonHom :
    IsMonHom (cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C) := by
  unfold cyclicMiddleMatrixSecondHom
  infer_instance

def cyclicMiddleMatrixCompositeHom :
    (projectiveCommGroupScheme W).overObj ⟶
      (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.toCommGroupSchemeOver.overObj :=
  nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb ≫
    (classifierNativeGroupIso R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)).hom.hom.hom ≫
    cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C

instance cyclicMiddleMatrixCompositeHom_isMonHom :
    IsMonHom (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C) := by
  unfold cyclicMiddleMatrixCompositeHom
  infer_instance

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCompositeHom_isMonHom
