import RequestProject.Vasiu.DeuringThreeGlobalKernelCyclicLabels

/-! The actual cyclic splitting reads as the multiples 0,NA,2NA of the
produced normalized higher generator, when its literal lower-section readback
is supplied by the checked normalization producer. No new kernel premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
  (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b))

@[reassoc] theorem globalKernelCyclicIso_higher_power
    (N : ℕ)
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (sourceCurve a b)).hom)
    (hA : ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N A).val = positiveKernelSection a b) (i : Fin 3) :
    Sigma.ι (fun _ : Fin 3 => Spec (CommRingCat.of K)) i ≫
      (globalKernelCyclicIso a b g hover hpoint hgeneric).hom ≫
      pullback.fst g (yOriginSection (targetCurve a b)) =
      ((schemeHomOverToOverHom A)^(N*i.val)).left := by
  have hA' : (schemeHomOverToOverHom A)^N = positiveKernelRepresentedSection a b := by
    rw [← (projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw_nsmul]
    apply Over.OverMorphism.ext
    exact hA
  rw [globalKernelCyclicIso_power, ← hA', ← pow_mul]

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelCyclicIso_higher_power
