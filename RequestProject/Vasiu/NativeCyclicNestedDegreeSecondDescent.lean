import RequestProject.Vasiu.NativeCyclicNestedDegreeQuotientData
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent

/-! The direct product-degree generator maps to the actual second-quotient
kernel generator under the normalized first map. Hence translations intertwine. -/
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
local notation "V" => cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb
local notation "P" => cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb
local notation "q" => cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb

theorem cyclicNestedDegreeSecondHom_finiteEtale_surjective :
    IsFinite (q).left ∧ Etale (q).left ∧ Surjective (q).left :=
  nativeCyclicHigherMarkedHom_finiteEtale_surjective V d N hd (cyclicNestedDegreeNative_level_unit e d N hu) P
    (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb)
    (cyclicNestedDegreeNative_basis R0 W e d N he hu A B hb)

theorem cyclicNestedDegreeSecondHom_epi : Epi (q).left := by
  have hq := cyclicNestedDegreeSecondHom_finiteEtale_surjective R0 W e d N he hd hu A B hb
  letI : Etale (q).left := hq.2.1
  letI : Surjective (q).left := hq.2.2
  exact Flat.epi_of_flat_of_surjective _

theorem cyclicNestedDegreeSecondHom_generator_descent {Z : Scheme}
    (f : projectiveScheme V ⟶ Z)
    (hf : ((projectiveCommGroupScheme V).sectionTranslationIso (nativeCyclicHigherKernelFirst V N P)).hom ≫ f = f) :
    ∃! g : (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.carrier ⟶ Z,
      (q).left ≫ g = f :=
  nativeCyclicHigherMarkedHom_generator_descent V d N hd (cyclicNestedDegreeNative_level_unit e d N hu) P
    (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb)
    (cyclicNestedDegreeNative_basis R0 W e d N he hu A B hb) f hf

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeSecondHom_generator_descent
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeSecondHom_epi
