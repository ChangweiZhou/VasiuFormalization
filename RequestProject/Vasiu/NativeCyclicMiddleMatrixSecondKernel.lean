import RequestProject.Vasiu.NativeCyclicMiddleMatrixQuotientData
import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel
import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant

/-! The direct product-degree generator maps to the actual second-quotient
kernel generator under the normalized first map. Hence translations intertwine. -/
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
local notation "V" => cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C
local notation "P" => cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C
local notation "q" => cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C

theorem cyclicMiddleMatrixSecondHom_generator_killed :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst V N P) ≫ q = 1 :=
  nativeCyclicHigherMarkedHom_first_killed V d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu) P
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

theorem cyclicMiddleMatrixSecondHom_generator_invariant :
    ((projectiveCommGroupScheme V).sectionTranslationIso (nativeCyclicHigherKernelFirst V N P)).hom ≫
      (q).left = (q).left :=
  (projectiveCommGroupScheme V).sectionTranslation_comp_of_killed _ q _
    (cyclicMiddleMatrixSecondHom_generator_killed R0 W e d N he hd hu A B hb C)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSecondHom_generator_invariant
