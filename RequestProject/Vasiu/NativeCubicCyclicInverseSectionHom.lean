import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionInvariance
import RequestProject.Vasiu.IntrinsicCyclicInverseLabelSectionHom

/-! Actual global cyclic quotient invariance, proved on the original stable
source cover from the literal invariant-ring quotient maps. No global action
invariance or graph-isomorphism hypothesis is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
local instance cyclicInverseLabelSeparated : IsSeparated (projectiveCommGroupScheme W).hom := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  change IsSeparated (structureMorphism W)
  infer_instance
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

noncomputable def nativeCyclicInverseSectionHom :=
  (projectiveCommGroupScheme W).cyclicInverseLabelSectionHom n P Q
    (hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn).1
    (hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn).2

theorem nativeCyclicInverseSectionHom_translation (c : Multiplicative (ZMod n)) :
    (projectiveCommGroupScheme W).quotientLabelTranslation
      (nativeCyclicInverseSectionHom W n P Q hn hb) c =
        nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹ := by
  exact (projectiveCommGroupScheme W).cyclicInverseLabelSectionHom_translation n P Q
    (hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn).1
    (hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hn).2 c

@[reassoc] theorem nativeCyclicInverseSectionHom_quotient_invariant
    (c : Multiplicative (ZMod n)) :
    (projectiveCommGroupScheme W).quotientLabelTranslation
      (nativeCyclicInverseSectionHom W n P Q hn hb) c ≫
        nativeCyclicGluedQuotientProjection W n hu P Q hn hb =
          nativeCyclicGluedQuotientProjection W n hu P Q hn hb := by
  rw [nativeCyclicInverseSectionHom_translation]
  exact nativeCyclicGluedQuotientProjection_invariant W n hu P Q hn hb c⁻¹

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicInverseSectionHom_quotient_invariant
