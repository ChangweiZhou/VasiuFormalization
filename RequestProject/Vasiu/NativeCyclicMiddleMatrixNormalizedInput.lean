import RequestProject.Vasiu.NativeCyclicNestedDegreeNormalizedInput
import RequestProject.Vasiu.OriginalMarkedFamilyMatrix

/-! Actual two-step input with an arbitrary integral residual matrix between
cyclic quotients. The first quotient is unchanged; its ordered full-three
marking and classifier are genuinely reselected. No kernel alignment is an
input. This is finite-stage geometry, not word independence. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

def cyclicMiddleMatrixMarkedSource : OriginalMarkedFamily R :=
  (nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).matrix
    (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right 3 (d*N)) (ZMod 3)) C)

def cyclicMiddleMatrixFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C).family.hom :=
  (nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).family.toCommGroupSchemeOver.matrixFirstSection
    (𝟙 _) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)
    (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) C.val

def cyclicMiddleMatrixSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C).family.hom :=
  (nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).family.toCommGroupSchemeOver.matrixSecondSection
    (𝟙 _) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)
    (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) C.val

theorem cyclicMiddleMatrix_basis :
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C).family.toCommGroupSchemeOver.IsDrinfeldBasisOver
      (3*(d*N)) (𝟙 _) (cyclicMiddleMatrixFirst W e d N he hu A B hb C)
      (cyclicMiddleMatrixSecond W e d N he hu A B hb C) := by
  have hn : 2 ≤ 3*(d*N) := by
    have hd := Nat.pos_of_ne_zero (NeZero.ne d)
    have hN := Nat.pos_of_ne_zero (NeZero.ne N)
    have := Nat.mul_pos hd hN
    omega
  exact (nativeCyclicHigherMarked_basis W e (d*N) he hu A B hb).matrix
    (nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).family.toCommGroupSchemeOver hn C

def cyclicMiddleMatrixNativeCurve : WeierstrassCurve R :=
  classifierNativeCurve R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)

instance cyclicMiddleMatrixNativeCurve_elliptic :
    (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C).IsElliptic :=
  classifierNativeCurve_elliptic R0 _

def cyclicMiddleMatrixNativeFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).hom :=
  classifierNativeSection R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)
    (cyclicMiddleMatrixFirst W e d N he hu A B hb C)

def cyclicMiddleMatrixNativeSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).hom :=
  classifierNativeSection R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)
    (cyclicMiddleMatrixSecond W e d N he hu A B hb C)

theorem cyclicMiddleMatrixNative_basis :
    (projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).IsDrinfeldBasisOver
      (d*(3*N)) (𝟙 _) (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)
      (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C) := by
  have hlevel : 3*(d*N)=d*(3*N) := by ac_rfl
  rw [← hlevel]
  apply (classifierNativeSection_basis_iff R0
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C) _ _ _).mpr
  exact cyclicMiddleMatrix_basis W e d N he hu A B hb C

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrix_basis
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixNative_basis
