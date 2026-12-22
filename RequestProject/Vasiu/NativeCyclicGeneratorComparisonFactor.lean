import RequestProject.Vasiu.NativeCyclicGeneratorInvariantDescent
import RequestProject.Vasiu.NativeCyclicNormalizedUpperKernel
import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant

/-! A cyclic generator lying in another actual cyclic subgroup produces a
factor between the SAME constructed quotients. Auxiliary second generators
may differ. The explicit power equality is the sole containment receiver. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q P' Q' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)
variable (hb' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P' Q')
variable (a : ℕ) (hP : schemeHomOverToOverHom P = (schemeHomOverToOverHom P')^a)
include hP

theorem nativeCyclic_generator_power_projection_invariant :
    ((projectiveCommGroupScheme W).sectionTranslationIso P).hom ≫
      nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb' =
      nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb' := by
  have hk : schemeHomOverToOverHom P' ≫
      (nativeCyclicQuotientGroupHom W n hu P' Q' hn hb').hom.hom = 1 := by
    simpa only [pow_one] using!
      nativeCyclicNormalizedUpper_first_killed W n hu P' Q' hn hb' 1 P' (pow_one _)
  have hkP : schemeHomOverToOverHom P ≫
      (nativeCyclicQuotientGroupHom W n hu P' Q' hn hb').hom.hom = 1 := by
    rw [hP,MonObj.pow_comp,hk,one_pow]
  exact (projectiveCommGroupScheme W).sectionTranslation_comp_of_killed
    (nativeCyclicQuotientCommGroup W n hu P' Q' hn hb')
    (nativeCyclicQuotientGroupHom W n hu P' Q' hn hb').hom.hom P hkP

def nativeCyclicGeneratorComparisonMap :
    nativeCyclicGluedQuotient W n hu P Q hn hb ⟶
      nativeCyclicGluedQuotient W n hu P' Q' hn hb' :=
  (nativeCyclic_generator_invariant_descent W n hu P Q hn hb
    (nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb')
    (nativeCyclic_generator_power_projection_invariant W n hu P P' Q' hn hb' a hP)).choose

@[reassoc] theorem nativeCyclicGeneratorComparisonMap_projection :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      nativeCyclicGeneratorComparisonMap W n hu P Q P' Q' hn hb hb' a hP =
      nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb' :=
  (nativeCyclic_generator_invariant_descent W n hu P Q hn hb
    (nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb')
    (nativeCyclic_generator_power_projection_invariant W n hu P P' Q' hn hb' a hP)).choose_spec.1

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclic_generator_power_projection_invariant
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGeneratorComparisonMap_projection
