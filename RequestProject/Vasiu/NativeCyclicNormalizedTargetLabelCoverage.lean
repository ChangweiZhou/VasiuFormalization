import RequestProject.Vasiu.NativeCyclicNormalizedUpperKernel
import RequestProject.Vasiu.NativeCubicCyclicKernelKilledNPreimage
import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientSeparated
import RequestProject.Vasiu.CyclicDegreeTargetTorsionLabelSurjective

/-! Actual target N-torsion label coverage for the constructed quotient of
an original elliptic cubic. All source geometry, target separatedness,
cyclic kernel, map surjectivity and kernel annihilation are produced. A
normalized upper full dN basis and invertibility of dN remain inputs. No
target torsion étaleness or full target-basis conclusion is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
theorem nativeCyclicUpperLevel_bound (d : ℕ) (hd : 2 ≤ d) (N : ℕ) [NeZero N] : 2 ≤ d*N := by
  have hle : d ≤ d*N := calc
    d = d*1 := by simp
    _ ≤ d*N := Nat.mul_le_mul_left d (NeZero.pos N)
  exact hd.trans hle

def nativeCyclicNormalizedTargetLabelMap
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d : ℕ) [NeZero d] (hu : IsUnit (d : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hd : 2 ≤ d)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _) P Q)
    (N : ℕ) [NeZero N]
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*N) (𝟙 _) A B)
    (hAP : (schemeHomOverToOverHom A)^N = schemeHomOverToOverHom P) :
    (∐ fun _ : Fin (N*N) => Spec (CommRingCat.of R)) ⟶ ((nativeCyclicQuotientCommGroup W d hu P Q hd hb).torsion N).carrier := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    letI : IsProper (structureMorphism W) := structureMorphism_isProper W
    change IsSeparated (structureMorphism W)
    infer_instance
  exact (projectiveCommGroupScheme W).cyclicDegreeTargetTorsionLabelMap (nativeCyclicQuotientCommGroup W d hu P Q hd hb) (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom d N
    (nativeCyclicUpperLevel_bound d hd N) A B hupper
    (nativeCyclicNormalizedUpper_first_killed W d hu P Q hd hb N A hAP)

theorem nativeCyclicNormalizedTargetLabelMap_surjective
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d : ℕ) [NeZero d] (hu : IsUnit (d : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hd : 2 ≤ d)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _) P Q)
    (N : ℕ) [NeZero N]
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*N) (𝟙 _) A B)
    (hAP : (schemeHomOverToOverHom A)^N = schemeHomOverToOverHom P)
    (hunit : IsUnit ((d*N : ℕ) : R)) :
    Surjective (nativeCyclicNormalizedTargetLabelMap W d hu P Q hd hb N A B hupper hAP) := by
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
  letI : Surjective ((nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom).left :=
    (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W d hu P Q hd hb).2.2
  have hbound := nativeCyclicUpperLevel_bound d hd N
  obtain ⟨hA,hB⟩ := hupper.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 (Spec (CommRingCat.of R))) hbound
  exact (projectiveCommGroupScheme W).cyclicDegreeTargetTorsionLabelMap_surjective (nativeCyclicQuotientCommGroup W d hu P Q hd hb) d N (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom
    (nativeCyclicQuotientProjection_mulByN W d hu P Q hd hb N)
    (nativeCyclicSchemeKernel_killedN W d hu P Q hd hb)
    A B hupper
    (nativeCyclicNormalizedUpper_first_killed W d hu P Q hd hb N A hAP)
    (Multiplicative (ZMod d)) (fun c => ((-c.toAdd).val : ZMod (d*N)))
    (nativeCyclicSchemeKernelComponentsIso W d hu P Q hd hb)
    (fun c => (nativeCyclicSchemeKernelComponentsIso_section W d hu P Q hd hb c).trans
      (nativeCyclicNormalizedUpper_kernel_readback W d P Q hd hb N A B hA hB hAP c))
    hbound
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicNormalizedTargetLabelMap_surjective
