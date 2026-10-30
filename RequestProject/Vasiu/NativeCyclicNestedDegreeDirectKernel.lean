import RequestProject.Vasiu.NativeCyclicNestedDegreeDirectInput
import RequestProject.Vasiu.NativeNestedKernelPower
import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant

/-! The actual direct degree-e*d quotient kills both its own generator and
the first-stage degree-e generator. No kernel containment is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
local notation "q" => cyclicNestedDegreeDirectHom W e d N he hd hu A B hb

theorem cyclicNestedDegreeDirectHom_generator_killed :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N A) ≫ q = 1 :=
  nativeCyclicHigherMarkedHom_first_killed W (e*d) N
    (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B
    (cyclicNestedDegree_product_basis W e d N A B hb)

theorem cyclicNestedDegreeDirectHom_firstStage_killed :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W (d*N) A) ≫ q = 1 := by
  rw [nativeCyclicHigherKernelFirst_multiple_power,MonObj.pow_comp,
    cyclicNestedDegreeDirectHom_generator_killed,one_pow]

theorem cyclicNestedDegreeDirectHom_generator_invariant :
    ((projectiveCommGroupScheme W).sectionTranslationIso (nativeCyclicHigherKernelFirst W N A)).hom ≫
      (q).left = (q).left :=
  (projectiveCommGroupScheme W).sectionTranslation_comp_of_killed _ q _
    (cyclicNestedDegreeDirectHom_generator_killed W e d N he hd hu A B hb)

theorem cyclicNestedDegreeDirectHom_firstStage_invariant :
    ((projectiveCommGroupScheme W).sectionTranslationIso (nativeCyclicHigherKernelFirst W (d*N) A)).hom ≫
      (q).left = (q).left :=
  (projectiveCommGroupScheme W).sectionTranslation_comp_of_killed _ q _
    (cyclicNestedDegreeDirectHom_firstStage_killed W e d N he hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeDirectHom_generator_invariant
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeDirectHom_firstStage_invariant
