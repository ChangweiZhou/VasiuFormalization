import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasis
import RequestProject.Vasiu.NativeGoodReductionTorsionFiniteEtale

/-! One original upper full dN basis produces the lower full d basis on the
same native elliptic curve. The first normalization is a literal power
readback. No lower basis, quotient, or compatible lift is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic

theorem nativeCyclicUpperBasis_lower
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
    (hunit : IsUnit ((d*N : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*N) (𝟙 _) A B) :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B) := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    letI : IsProper (structureMorphism W) := structureMorphism_isProper W
    change IsSeparated (structureMorphism W)
    infer_instance
  letI : SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  have hdunit : IsUnit (d : R) := by
    have hm : IsUnit ((d : R)*(N : R)) := by simpa only [Nat.cast_mul] using! hunit
    exact isUnit_of_mul_isUnit_left hm
  letI : Etale ((projectiveCommGroupScheme W).torsion (d*N)).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W (d*N) hunit).2
  letI : Etale ((projectiveCommGroupScheme W).torsion d).hom :=
    (ellipticCubicAbelianScheme_torsion_finiteEtale W d hdunit).2
  have hbound : 2 ≤ d*N := hd.trans (by
    calc d = d*1 := by simp
         _ ≤ d*N := Nat.mul_le_mul_left d (NeZero.pos N))
  have hdiv : d*N/d=N := Nat.mul_div_cancel_left N (NeZero.pos d)
  simpa only [hdiv] using! hupper.lower (projectiveCommGroupScheme W) hbound (dvd_mul_right d N)

theorem nativeCyclicUpperBasis_first_normalization
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (N : ℕ)
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom) :
    (schemeHomOverToOverHom A)^N =
      schemeHomOverToOverHom
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A) :=
  ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw_nsmul _ N A).symm
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicUpperBasis_lower
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicUpperBasis_first_normalization
