import RequestProject.Vasiu.NativeCyclicNormalizedTargetLabelCoverage
import RequestProject.Vasiu.CyclicDegreeTargetBasisOfCoverage

/-! Same actual cyclic quotient: target full-basis conclusion conditional only
on the still-explicit target torsion étaleness, normalized upper full basis
and invertible upper level. Target torsion étaleness is NOT derived here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
theorem nativeCyclicNormalizedTarget_isDrinfeldBasis
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d : ℕ) [NeZero d] (hu : IsUnit (d : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hd : 2 ≤ d)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _) P Q)
    (N : ℕ) [NeZero N]
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*N) (𝟙 _) A B)
    (hAP : (schemeHomOverToOverHom A)^N = schemeHomOverToOverHom P)
    (hunit : IsUnit ((d*N : ℕ) : R)) [Etale ((nativeCyclicQuotientCommGroup W d hu P Q hd hb).torsion N).hom] :
    (nativeCyclicQuotientCommGroup W d hu P Q hd hb).IsDrinfeldBasisOver N (𝟙 (Spec (CommRingCat.of R)))
      ((projectiveCommGroupScheme W).cyclicImageFirst (nativeCyclicQuotientCommGroup W d hu P Q hd hb) (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom A) ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (nativeCyclicQuotientCommGroup W d hu P Q hd hb) d (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom B) := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    letI : IsProper (structureMorphism W) := structureMorphism_isProper W
    change IsSeparated (structureMorphism W)
    infer_instance
  letI : SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : IsSeparated (nativeCyclicQuotientCommGroup W d hu P Q hd hb).hom :=
    nativeCyclicGluedQuotientStructure_isSeparated W d hu P Q hd hb
  letI : Etale ((projectiveCommGroupScheme W).torsion (d*N)).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W (d*N) hunit).2
  have hbound := nativeCyclicUpperLevel_bound d hd N
  obtain ⟨hA,hB⟩ := hupper.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 (Spec (CommRingCat.of R))) hbound
  letI : Surjective ((projectiveCommGroupScheme W).cyclicDegreeTargetTorsionLabelMap
      (nativeCyclicQuotientCommGroup W d hu P Q hd hb)
      (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom d N hbound A B hupper
      (nativeCyclicNormalizedUpper_first_killed W d hu P Q hd hb N A hAP)) := by
    change Surjective (nativeCyclicNormalizedTargetLabelMap W d hu P Q hd hb N A B hupper hAP)
    exact nativeCyclicNormalizedTargetLabelMap_surjective W d hu P Q hd hb N A B hupper hAP hunit
  exact (projectiveCommGroupScheme W).cyclicDegreeTarget_isDrinfeldBasis_of_coverage (nativeCyclicQuotientCommGroup W d hu P Q hd hb) d N (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom A B hupper hbound
    (nativeCyclicNormalizedUpper_first_killed W d hu P Q hd hb N A hAP)
    (Multiplicative (ZMod d)) (fun c => ((-c.toAdd).val : ZMod (d*N)))
    (nativeCyclicSchemeKernelComponentsIso W d hu P Q hd hb)
    (fun c => (nativeCyclicSchemeKernelComponentsIso_section W d hu P Q hd hb c).trans
      (nativeCyclicNormalizedUpper_kernel_readback W d P Q hd hb N A B hA hB hAP c))
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicNormalizedTarget_isDrinfeldBasis
