import RequestProject.Vasiu.IntrinsicCyclicGeneratorTranslationInvariant
import RequestProject.Vasiu.NativeCubicCyclicDualMultiplication

/-! The SAME actual cyclic quotient has arbitrary-target descent from just
invariance under its original first generator, not a supplied kernel cocycle. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

include hb in
theorem nativeCyclic_generator_invariant_descent {Z : Scheme} (f : projectiveScheme W ⟶ Z)
    (hf : ((projectiveCommGroupScheme W).sectionTranslationIso P).hom ≫ f = f) :
    ∃! h : nativeCyclicGluedQuotient W n hu P Q hn hb ⟶ Z,
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫ h = f := by
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  letI : IsFinite (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.1
  letI : Etale (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.2.1
  letI : Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.2.2
  letI : IsIso (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)) :=
    nativeCyclicGluedQuotientGraphs_isIso W n hu P Q hn hb
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) f
  apply (cancel_epi (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb))).mp
  apply Sigma.hom_ext
  intro c
  simp only [← Category.assoc,Sigma.ι_desc,nativeCyclicGluedQuotientGraph_fst,
    nativeCyclicGluedQuotientGraph_snd,Category.id_comp]
  rw [← nativeCyclicInverseSectionHom_translation]
  exact ((projectiveCommGroupScheme W).cyclicGenerator_translation_invariant n P Q _ _ f hf c).symm

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclic_generator_invariant_descent
