import RequestProject.Vasiu.DeuringThreeGlobalKernelSections

/-! Genuine coverage by the three literal field-section components, deduced
from the two open kernel charts and their actual scheme splittings. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)

theorem originKernelSplit_point_cases (q : Spec (CommRingCat.of (OriginKernelQuotient a b))) :
    (∃ r : Spec (CommRingCat.of K),
      (originKernelSplitSchemeIso a b).hom ((coprod.inl : Spec (CommRingCat.of K) ⟶ _) r) = q) ∨
    (∃ r : Spec (CommRingCat.of K),
      (originKernelSplitSchemeIso a b).hom ((coprod.inr : Spec (CommRingCat.of K) ⟶ _) r) = q) := by
  let t := (originKernelSplitSchemeIso a b).inv q
  have ht : (originKernelSplitSchemeIso a b).hom t = q := by
    change ((originKernelSplitSchemeIso a b).inv ≫ (originKernelSplitSchemeIso a b).hom) q = q
    rw [Iso.inv_hom_id]
    rfl
  obtain ⟨r | r, hr⟩ := (coprodMk (Spec (CommRingCat.of K)) (Spec (CommRingCat.of K))).surjective t
  · left
    refine ⟨r, ?_⟩
    simpa only [coprodMk_inl] using! (congrArg (originKernelSplitSchemeIso a b).hom hr).trans ht
  · right
    refine ⟨r, ?_⟩
    simpa only [coprodMk_inr] using! (congrArg (originKernelSplitSchemeIso a b).hom hr).trans ht

variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
  (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b))

def globalKernelSection (i : Fin 3) : Spec (CommRingCat.of K) ⟶ GlobalKernel a b g :=
  ![globalKernelOriginSection a b g hgeneric,
    globalKernelNegativeSection a b g hgeneric,
    globalKernelPositiveSection a b g hover hpoint hgeneric] i

instance globalKernelSection_isOpenImmersion (i : Fin 3) :
    IsOpenImmersion (globalKernelSection a b g hover hpoint hgeneric i) := by
  fin_cases i
  · change IsOpenImmersion (globalKernelOriginSection a b g hgeneric)
    infer_instance
  · change IsOpenImmersion (globalKernelNegativeSection a b g hgeneric)
    infer_instance
  · change IsOpenImmersion (globalKernelPositiveSection a b g hover hpoint hgeneric)
    infer_instance

theorem globalKernelSection_cover (p : GlobalKernel a b g) :
    ∃ (i : Fin 3) (r : Spec (CommRingCat.of K)),
      globalKernelSection a b g hover hpoint hgeneric i r = p := by
  have hp : p ∈ (globalKernelOriginChart a b g hgeneric).opensRange ⊔
      (globalKernelInverseOriginChart a b g hover hpoint hgeneric).opensRange := by
    rw [globalKernel_actualTwoCharts_cover]
    trivial
  rcases hp with hp | hp
  · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
    rcases originKernelSplit_point_cases a b q with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨0, r, ?_⟩
      change globalKernelOriginChart a b g hgeneric
        ((originKernelSplitSchemeIso a b).hom ((coprod.inl : Spec (CommRingCat.of K) ⟶
          Spec (CommRingCat.of K) ⨿ Spec (CommRingCat.of K)) r)) = p
      rw [hr, hq]
    · refine ⟨1, r, ?_⟩
      change globalKernelOriginChart a b g hgeneric
        ((originKernelSplitSchemeIso a b).hom ((coprod.inr : Spec (CommRingCat.of K) ⟶
          Spec (CommRingCat.of K) ⨿ Spec (CommRingCat.of K)) r)) = p
      rw [hr, hq]
  · obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
    rcases originKernelSplit_point_cases a b q with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨0, r, ?_⟩
      change globalKernelOriginSection a b g hgeneric r = p
      rw [← globalKernelOriginSection_negation a b g hover hpoint hgeneric]
      change globalKernelInverseOriginChart a b g hover hpoint hgeneric
        ((originKernelSplitSchemeIso a b).hom ((coprod.inl : Spec (CommRingCat.of K) ⟶
          Spec (CommRingCat.of K) ⨿ Spec (CommRingCat.of K)) r)) = p
      rw [hr, hq]
    · refine ⟨2, r, ?_⟩
      change globalKernelInverseOriginChart a b g hover hpoint hgeneric
        ((originKernelSplitSchemeIso a b).hom ((coprod.inr : Spec (CommRingCat.of K) ⟶
          Spec (CommRingCat.of K) ⨿ Spec (CommRingCat.of K)) r)) = p
      rw [hr, hq]

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelSection_cover
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelSection_isOpenImmersion
