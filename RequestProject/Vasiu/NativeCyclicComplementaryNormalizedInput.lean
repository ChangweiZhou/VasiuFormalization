import RequestProject.Vasiu.OriginalMarkedClassifierNativeSections
import RequestProject.Vasiu.OriginalMarkedFamilySwap
import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyData
import RequestProject.Crystalline.IntrinsicDrinfeldBasisSwap

/-! The ACTUAL second native source in the complementary cyclic operation.
Start with full d*(3*(d*N)) markings, form the first quotient, swap its
markings, and normalize using its NEW classifier. Its full d*(3*N) input
basis is produced, not supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

def cyclicComplementaryMarkedSource : OriginalMarkedFamily R :=
  (nativeCyclicHigherMarkedFamily W d (d*N) hd hu A B hb).swap

def cyclicComplementaryNativeCurve : WeierstrassCurve R :=
  classifierNativeCurve R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)

instance cyclicComplementaryNativeCurve_elliptic :
    (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb).IsElliptic :=
  classifierNativeCurve_elliptic R0 _

def cyclicComplementaryNativeFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).hom :=
  classifierNativeSection R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)
    (nativeCyclicHigherMarkedSecond W d (d*N) hd hu A B hb)

def cyclicComplementaryNativeSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).hom :=
  classifierNativeSection R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)
    (nativeCyclicHigherMarkedFirst W d (d*N) hd hu A B hb)

theorem cyclicComplementaryNative_basis :
    (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).IsDrinfeldBasisOver
      (d*(3*N)) (𝟙 _) (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
      (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb) := by
  have hlevel : 3*(d*N)=d*(3*N) := by ac_rfl
  rw [← hlevel]
  apply (classifierNativeSection_basis_iff R0
    (cyclicComplementaryMarkedSource W d N hd hu A B hb) _ _ _).mpr
  exact (nativeCyclicHigherMarked_basis W d (d*N) hd hu A B hb).swap
    (nativeCyclicHigherMarkedFamily W d (d*N) hd hu A B hb).family.toCommGroupSchemeOver

include hu in
theorem cyclicComplementaryNative_level_unit : IsUnit ((d*(3*N) : ℕ) : R) := by
  have hlevel : d*(3*(d*N))=d*(d*(3*N)) := by ac_rfl
  rw [hlevel,Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryNative_basis
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryNative_level_unit
