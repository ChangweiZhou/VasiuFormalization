import RequestProject.Vasiu.CyclicQuotientDescentInStages
import RequestProject.Vasiu.NativeCyclicNestedDegreeFirstDescent
import RequestProject.Vasiu.NativeCyclicNestedDegreeFirstGeometry
import RequestProject.Vasiu.NativeCyclicNestedDegreeSecondDescent
import RequestProject.Vasiu.NativeCyclicNestedDegreeDirectDescent
import RequestProject.Vasiu.NativeCyclicNestedDegreeFirstKernel
import RequestProject.Vasiu.NativeCyclicNestedDegreeSecondKernel
import RequestProject.Vasiu.NativeCyclicNestedDegreeDirectKernel

/-! Actual same-direction nested quotient equals the direct product-degree
quotient. Every descent, translation, and epi input is produced from the
original native full-basis construction; no comparison is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
local notation "V" => cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb
local notation "P" => cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb
local notation "q₁" => cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb
local notation "q₂" => cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb
local notation "q" => cyclicNestedDegreeDirectHom W e d N he hd hu A B hb
local notation "J" => cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb
local notation "D" => cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb

theorem cyclicNestedDegree_exists_comparison :
    ∃ c : (J).family.carrier ≅ (D).family.carrier,
      ((q₁).left ≫ (q₂).left) ≫ c.hom = (q).left ∧
        (q).left ≫ c.inv = (q₁).left ≫ (q₂).left := by
  letI : Epi (q₁).left := cyclicNestedDegreeFirstHom_epi R0 W e d N he hu A B hb
  letI : Epi (q₂).left := cyclicNestedDegreeSecondHom_epi R0 W e d N he hd hu A B hb
  letI : Epi (q).left := cyclicNestedDegreeDirectHom_epi W e d N he hd hu A B hb
  exact cyclicQuotient_descent_in_stages (q₁).left (q₂).left (q).left
    ((projectiveCommGroupScheme W).sectionTranslationIso (nativeCyclicHigherKernelFirst W (d*N) A)).hom
    ((projectiveCommGroupScheme W).sectionTranslationIso (nativeCyclicHigherKernelFirst W N A)).hom
    ((projectiveCommGroupScheme V).sectionTranslationIso (nativeCyclicHigherKernelFirst V N P)).hom
    (fun f hf => cyclicNestedDegreeFirstHom_generator_descent R0 W e d N he hu A B hb f hf)
    (fun f hf => cyclicNestedDegreeSecondHom_generator_descent R0 W e d N he hd hu A B hb f hf)
    (fun f hf => cyclicNestedDegreeDirectHom_generator_descent W e d N he hd hu A B hb f hf)
    (cyclicNestedDegreeDirectHom_firstStage_invariant W e d N he hd hu A B hb)
    (cyclicNestedDegreeDirectHom_generator_invariant W e d N he hd hu A B hb)
    (cyclicNestedDegreeSecondHom_generator_invariant R0 W e d N he hd hu A B hb)
    (cyclicNestedDegreeFirstHom_translation R0 W e d N he hu A B hb)

def cyclicNestedDegreeComparisonIso : (J).family.carrier ≅ (D).family.carrier :=
  Classical.choose (cyclicNestedDegree_exists_comparison R0 W e d N he hd hu A B hb)

theorem cyclicNestedDegreeComparisonIso_projection :
    ((q₁).left ≫ (q₂).left) ≫ (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom = (q).left :=
  (Classical.choose_spec (cyclicNestedDegree_exists_comparison R0 W e d N he hd hu A B hb)).1

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegree_exists_comparison
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeComparisonIso_projection
