import RequestProject.Vasiu.IntrinsicThreeSelectedBasisLift
import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEqHigherBasis
import RequestProject.Vasiu.DeuringThreePositiveKernelSection

/-! A selected actual lower section is aligned with the first generator of an
actual transported higher basis. This receiver consumes the explicit section
readback produced by integral tangent normalization; no kernel is supplied. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
open DeuringThreeCandidate
variable {K : Type u} [Field K]

theorem exists_selected_normalized_higher_basis
    (W : WeierstrassCurve K) [W.IsElliptic]
    (a b : K) [(sourceCurve a b).IsElliptic]
    (v : WeierstrassCurve.VariableChange K) (hv : v • W = sourceCurve a b)
    (N : ℕ) [NeZero N]
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (3*N) (𝟙 _) P Q)
    (i : Fin 4)
    (hselected : positiveKernelSection a b ≫
        (projectiveVariableChangeIsoOfCurveEq W v (sourceCurve a b) hv).hom =
      ((projectiveCommGroupScheme W).threeFourSection
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N P)
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N Q) i).val) :
    ∃ A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
        (projectiveCommGroupScheme (sourceCurve a b)).hom,
      (projectiveCommGroupScheme (sourceCurve a b)).IsDrinfeldBasisOver (3*N) (𝟙 _) A B ∧
      ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) N A).val = positiveKernelSection a b := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    change IsSeparated (structureMorphism W)
    infer_instance
  have hN : 2 ≤ 3*N := by have := NeZero.pos N; omega
  obtain ⟨A, B, hAB, hA⟩ :=
    (projectiveCommGroupScheme W).exists_basis_with_selected_lower_first P Q hb hN N i
  let P0 : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (sourceCurve a b)).hom :=
    ⟨positiveKernelSection a b,
      affineAlgSection_over (sourceCurve a b) (positiveKernelAffineMap a b)⟩
  let E := curveEqSectionEquiv W v (sourceCurve a b) hv (𝟙 (Spec (CommRingCat.of K)))
  refine ⟨E.symm A, E.symm B,
    curveEqSectionEquiv_symm_basis W v (sourceCurve a b) hv (𝟙 _) (3*N) A B hAB, ?_⟩
  have hl := curveEqSectionEquiv_symm_lower_first W v (sourceCurve a b) hv (𝟙 _) N A P0
    ((congrArg Subtype.val hA).trans hselected.symm)
  exact congrArg Subtype.val hl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.exists_selected_normalized_higher_basis
