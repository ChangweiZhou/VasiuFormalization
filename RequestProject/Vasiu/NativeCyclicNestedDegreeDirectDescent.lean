import RequestProject.Vasiu.NativeCyclicNestedDegreeDirectInput
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent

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

theorem cyclicNestedDegreeDirectHom_finiteEtale_surjective :
    IsFinite (q).left ∧ Etale (q).left ∧ Surjective (q).left :=
  nativeCyclicHigherMarkedHom_finiteEtale_surjective W (e*d) N (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B (cyclicNestedDegree_product_basis W e d N A B hb)

theorem cyclicNestedDegreeDirectHom_epi : Epi (q).left := by
  have hq := cyclicNestedDegreeDirectHom_finiteEtale_surjective W e d N he hd hu A B hb
  letI : Etale (q).left := hq.2.1
  letI : Surjective (q).left := hq.2.2
  exact Flat.epi_of_flat_of_surjective _

theorem cyclicNestedDegreeDirectHom_generator_descent {Z : Scheme}
    (f : projectiveScheme W ⟶ Z)
    (hf : ((projectiveCommGroupScheme W).sectionTranslationIso (nativeCyclicHigherKernelFirst W N A)).hom ≫ f = f) :
    ∃! g : (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).family.carrier ⟶ Z,
      (q).left ≫ g = f :=
  nativeCyclicHigherMarkedHom_generator_descent W (e*d) N (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B (cyclicNestedDegree_product_basis W e d N A B hb) f hf

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeDirectHom_generator_descent
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeDirectHom_epi
