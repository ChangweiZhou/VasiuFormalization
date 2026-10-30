import RequestProject.Vasiu.OriginalMarkedClassifierNativeSections
import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyData

/-! Actual same-direction nested-degree input. From full e*(3*(d*N))
markings, first quotient by degree e and retain the ordered images (qA,e*qB).
Normalize this SAME marked family by its new classifier; the second degree-d
full basis and invertibility are produced, not supplied. -/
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

def cyclicNestedDegreeMarkedSource : OriginalMarkedFamily R :=
  nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb

def cyclicNestedDegreeNativeCurve : WeierstrassCurve R :=
  classifierNativeCurve R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)

instance cyclicNestedDegreeNativeCurve_elliptic :
    (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb).IsElliptic :=
  classifierNativeCurve_elliptic R0 _

def cyclicNestedDegreeNativeFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).hom :=
  classifierNativeSection R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)
    (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)

def cyclicNestedDegreeNativeSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).hom :=
  classifierNativeSection R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)
    (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb)

theorem cyclicNestedDegreeNative_basis :
    (projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).IsDrinfeldBasisOver
      (d*(3*N)) (𝟙 _) (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb)
      (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb) := by
  have hlevel : 3*(d*N)=d*(3*N) := by ac_rfl
  rw [← hlevel]
  apply (classifierNativeSection_basis_iff R0
    (cyclicNestedDegreeMarkedSource W e d N he hu A B hb) _ _ _).mpr
  exact nativeCyclicHigherMarked_basis W e (d*N) he hu A B hb

include hu in
theorem cyclicNestedDegreeNative_level_unit : IsUnit ((d*(3*N) : ℕ) : R) := by
  have hlevel : e*(3*(d*N))=e*(d*(3*N)) := by ac_rfl
  rw [hlevel,Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeNative_basis
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeNative_level_unit
