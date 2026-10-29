import RequestProject.Vasiu.DeuringThreeNormalizedHigherTargetBasisApplication
import RequestProject.Vasiu.DeuringThreeFiniteFlatGroupHom

/-! Actual full three-power level descends through the constructed Deuring
morphism. The map, native group law, surjectivity, whole kernel and its exact
labels are all produced; no cyclic quotient or target coverage is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : (targetCurve a b).IsElliptic := target_isElliptic a b

theorem exists_normalized_threePower_target_basis
    (h3 : IsUnit (3 : K)) (n : ℕ)
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (sourceCurve a b)).hom)
    (hb : (projectiveCommGroupScheme (sourceCurve a b)).IsDrinfeldBasisOver (3*3^n) (𝟙 _) A B)
    (hA : ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (3^n) A).val = positiveKernelSection a b) :
    ∃ C D : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
        (projectiveCommGroupScheme (targetCurve a b)).hom,
      (projectiveCommGroupScheme (targetCurve a b)).IsDrinfeldBasisOver (3^n) (𝟙 _) C D := by
  obtain ⟨g,hover,hgeneric,hpoint,hgroup,hmul,hfinite,hflat,hsurj⟩ :=
    exists_finiteFlatSurjectiveGlobalGroupHom a b
  exact normalized_threePower_target_basis_of_globalMap a b h3 n A B hb hA
    g hover hpoint hgeneric hgroup (hmul (3^n)) hsurj

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.exists_normalized_threePower_target_basis
