import RequestProject.Vasiu.DeuringThreeGlobalKernelComponentsIso
import RequestProject.Vasiu.DeuringThreeKernelSectionTripling

/-! Reindex the actual kernel splitting to the cyclic order O,P,2P.
The third component is identified by the checked native tangent group law. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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

def globalKernelCyclicIso :
    (∐ fun _ : Fin 3 => Spec (CommRingCat.of K)) ≅ GlobalKernel a b g :=
  Sigma.reindex (Equiv.swap (1 : Fin 3) 2) (fun _ : Fin 3 => Spec (CommRingCat.of K)) ≪≫
    globalKernelComponentsIso a b g hover hpoint hgeneric

@[reassoc] theorem globalKernelCyclicIso_component (i : Fin 3) :
    Sigma.ι (fun _ : Fin 3 => Spec (CommRingCat.of K)) i ≫
      (globalKernelCyclicIso a b g hover hpoint hgeneric).hom =
      globalKernelSection a b g hover hpoint hgeneric (Equiv.swap (1 : Fin 3) 2 i) := by
  have h := Sigma.ι_reindex_hom (Equiv.swap (1 : Fin 3) 2)
    (fun _ : Fin 3 => Spec (CommRingCat.of K)) i
  have hw := congrArg (fun f => f ≫ (globalKernelComponentsIso a b g hover hpoint hgeneric).hom) h
  simpa only [globalKernelCyclicIso, Iso.trans_hom, Category.assoc] using!
    hw.trans (globalKernelComponentsIso_component a b g hover hpoint hgeneric _)

@[reassoc] theorem globalKernelCyclicIso_power (i : Fin 3) :
    Sigma.ι (fun _ : Fin 3 => Spec (CommRingCat.of K)) i ≫
      (globalKernelCyclicIso a b g hover hpoint hgeneric).hom ≫
      pullback.fst g (yOriginSection (targetCurve a b)) =
      ((positiveKernelRepresentedSection a b)^i.val).left := by
  rw [globalKernelCyclicIso_component_assoc]
  fin_cases i
  · change globalKernelOriginSection a b g hgeneric ≫ pullback.fst _ _ = _
    simpa only [pow_zero] using! globalKernelOriginSection_fst a b g hgeneric
  · change globalKernelPositiveSection a b g hover hpoint hgeneric ≫ pullback.fst _ _ = _
    simpa only [pow_one] using! globalKernelPositiveSection_fst a b g hover hpoint hgeneric
  · change globalKernelNegativeSection a b g hgeneric ≫ pullback.fst _ _ =
      ((positiveKernelRepresentedSection a b)^2).left
    rw [pow_two, positiveKernelRepresentedSection_square]
    exact globalKernelNegativeSection_fst a b g hgeneric

@[reassoc] theorem globalKernelCyclicIso_over :
    (globalKernelCyclicIso a b g hover hpoint hgeneric).hom ≫
      pullback.snd g (yOriginSection (targetCurve a b)) =
      Sigma.desc (fun _ : Fin 3 => 𝟙 (Spec (CommRingCat.of K))) := by
  apply Sigma.hom_ext
  intro i
  rw [globalKernelCyclicIso_component_assoc, Sigma.ι_desc]
  fin_cases i
  · exact globalKernelOriginSection_snd a b g hgeneric
  · exact globalKernelPositiveSection_snd a b g hover hpoint hgeneric
  · exact globalKernelNegativeSection_snd a b g hgeneric

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelCyclicIso_power
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelCyclicIso_over
