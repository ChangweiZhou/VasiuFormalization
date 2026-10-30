import RequestProject.Vasiu.NativeCyclicSectionImageZero
import RequestProject.Vasiu.CyclicInverseKernelUpperIndexReadback
import RequestProject.Vasiu.CyclicInverseLabelFirstSection

/-! The actual inverse-labelled scheme kernel has the required upper-basis
indices, and kills the normalized first upper generator. Neither readback
nor a kernel factorization is an extra premise. The upper basis and [N]A=P
remain explicit inputs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
theorem nativeCyclicNormalizedUpper_first_killed
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d : ℕ) [NeZero d] (hu : IsUnit (d : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hd : 2 ≤ d)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d
      (𝟙 (Spec (CommRingCat.of R))) P Q)
    (N : ℕ) (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hAP : (schemeHomOverToOverHom A)^N = schemeHomOverToOverHom P) :
    ((schemeHomOverToOverHom A)^N) ≫
      (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom = 1 := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    letI : IsProper (structureMorphism W) := structureMorphism_isProper W
    change IsSeparated (structureMorphism W)
    infer_instance
  rw [hAP]
  apply Over.OverMorphism.ext
  have hp := (projectiveCommGroupScheme W).cyclicInverseLabelSectionHom_first d P Q
    (hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 (Spec (CommRingCat.of R))) hd).1
    (hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 (Spec (CommRingCat.of R))) hd).2
  have h := nativeCyclicInverseSection_image_sourceZero W d hu P Q hd hb
    (Multiplicative.ofAdd (-1))
  change ((projectiveCommGroupScheme W).cyclicInverseLabelSectionHom d P Q _ _ (Multiplicative.ofAdd (-1))).left ≫
    nativeCyclicGluedQuotientProjection W d hu P Q hd hb = _ at h
  rw [hp] at h
  change P.val ≫ nativeCyclicGluedQuotientProjection W d hu P Q hd hb =
    (projectiveCommGroupScheme W).one ≫ nativeCyclicGluedQuotientProjection W d hu P Q hd hb
  exact h

theorem nativeCyclicNormalizedUpper_kernel_readback
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d : ℕ) [NeZero d]
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hd : 2 ≤ d)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d
      (𝟙 (Spec (CommRingCat.of R))) P Q)
    (N : ℕ) [NeZero N] (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hA : (schemeHomOverToOverHom A)^(d*N)=1)
    (hB : (schemeHomOverToOverHom B)^(d*N)=1)
    (hAP : (schemeHomOverToOverHom A)^N = schemeHomOverToOverHom P)
    (c : Multiplicative (ZMod d)) :
    (nativeCyclicInverseSectionHom W d P Q hd hb c).left =
      (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 (Spec (CommRingCat.of R))) A B
        (DrinfeldIndex.pairEquiv
          ((N : ZMod (d*N)) * ((-c.toAdd).val : ZMod (d*N)),0)) := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    letI : IsProper (structureMorphism W) := structureMorphism_isProper W
    change IsSeparated (structureMorphism W)
    infer_instance
  exact (projectiveCommGroupScheme W).cyclicInverseLabelSectionHom_upperIndex_left d N P Q A B
    (hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 (Spec (CommRingCat.of R))) hd).1
    (hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 (Spec (CommRingCat.of R))) hd).2 hA hB hAP c
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicNormalizedUpper_first_killed
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicNormalizedUpper_kernel_readback
