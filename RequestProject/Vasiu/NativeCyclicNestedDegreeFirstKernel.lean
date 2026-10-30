import RequestProject.Vasiu.NativeCyclicNestedDegreeFirstHom
import RequestProject.Vasiu.NativeCyclicNestedDegreeKernelOverHom
import RequestProject.Vasiu.NativeSectionTranslationGroupHomNaturality

/-! The direct product-degree generator maps to the actual second-quotient
kernel generator under the normalized first map. Hence translations intertwine. -/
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
local notation "V" => cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb
local notation "P" => cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb
local notation "q" => cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb

theorem cyclicNestedDegreeFirstHom_kernel :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N A) ≫ q =
      schemeHomOverToOverHom (nativeCyclicHigherKernelFirst V N P) := by
  unfold cyclicNestedDegreeFirstHom
  rw [← Category.assoc]
  exact (cyclicNestedDegreeNativeFirst_kernel_overHom R0 W e d N he hu A B hb).symm

theorem cyclicNestedDegreeFirstHom_translation :
    ((projectiveCommGroupScheme W).sectionTranslationIso (nativeCyclicHigherKernelFirst W N A)).hom ≫
      (q).left = (q).left ≫
        ((projectiveCommGroupScheme V).sectionTranslationIso (nativeCyclicHigherKernelFirst V N P)).hom :=
  (projectiveCommGroupScheme W).sectionTranslation_comp_hom (projectiveCommGroupScheme V) q _ _
    (cyclicNestedDegreeFirstHom_kernel R0 W e d N he hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeFirstHom_kernel
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeFirstHom_translation
