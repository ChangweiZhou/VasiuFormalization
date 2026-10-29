import RequestProject.Vasiu.DeuringThreeGlobalKernelThreeSectionsCover
import RequestProject.Vasiu.DeuringThreeKernelSectionsDisjoint

/-! The genuine scheme-theoretic kernel is the disjoint union of the three
literal sections O,-P,P. Both coverage and disjointness are proved for the
actual morphism; this is not a supplied cyclic-kernel or degree premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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

private theorem range_disjoint_of_comp {X Y Z T : Scheme.{u}}
    (f : X ⟶ Z) (h : Y ⟶ Z) (k : Z ⟶ T)
    (hd : Disjoint (Set.range (f ≫ k)) (Set.range (h ≫ k))) :
    Disjoint (Set.range f) (Set.range h) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx⟩ ⟨y, hy⟩
  apply Set.disjoint_left.mp hd
  · exact ⟨x, congrArg k hx⟩
  · exact ⟨y, congrArg k hy⟩

theorem globalKernelSections_pairwise_disjoint :
    Pairwise (fun i j : Fin 3 => Disjoint
      (Set.range (globalKernelSection a b g hover hpoint hgeneric i))
      (Set.range (globalKernelSection a b g hover hpoint hgeneric j))) := by
  have hON : Disjoint (Set.range (globalKernelOriginSection a b g hgeneric))
      (Set.range (globalKernelNegativeSection a b g hgeneric)) := by
    apply range_disjoint_of_comp _ _ (pullback.fst g (yOriginSection (targetCurve a b)))
    rw [globalKernelOriginSection_fst, globalKernelNegativeSection_fst]
    exact origin_negativeKernelSection_disjoint a b
  have hOP : Disjoint (Set.range (globalKernelOriginSection a b g hgeneric))
      (Set.range (globalKernelPositiveSection a b g hover hpoint hgeneric)) := by
    apply range_disjoint_of_comp _ _ (pullback.fst g (yOriginSection (targetCurve a b)))
    rw [globalKernelOriginSection_fst, globalKernelPositiveSection_fst]
    exact origin_positiveKernelSection_disjoint a b
  have hPN : Disjoint (Set.range (globalKernelPositiveSection a b g hover hpoint hgeneric))
      (Set.range (globalKernelNegativeSection a b g hgeneric)) := by
    apply range_disjoint_of_comp _ _ (pullback.fst g (yOriginSection (targetCurve a b)))
    rw [globalKernelPositiveSection_fst, globalKernelNegativeSection_fst]
    exact positive_negativeKernelSection_disjoint a b
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  all_goals dsimp only [globalKernelSection, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact hON
  · exact hOP
  · exact hON.symm
  · exact hPN.symm
  · exact hOP.symm
  · exact hPN

def globalKernelComponentsMap :
    (∐ fun _ : Fin 3 => Spec (CommRingCat.of K)) ⟶ GlobalKernel a b g :=
  Sigma.desc (globalKernelSection a b g hover hpoint hgeneric)

instance globalKernelComponentsMap_isOpenImmersion :
    IsOpenImmersion (globalKernelComponentsMap a b g hover hpoint hgeneric) :=
  isOpenImmersion_sigmaDesc _ _ (globalKernelSections_pairwise_disjoint a b g hover hpoint hgeneric)

theorem globalKernelComponentsMap_surjective :
    Function.Surjective (globalKernelComponentsMap a b g hover hpoint hgeneric) := by
  intro p
  obtain ⟨i, r, hr⟩ := globalKernelSection_cover a b g hover hpoint hgeneric p
  refine ⟨Sigma.ι (fun _ : Fin 3 => Spec (CommRingCat.of K)) i r, ?_⟩
  rw [← Scheme.Hom.comp_apply, globalKernelComponentsMap, Sigma.ι_desc]
  exact hr

instance globalKernelComponentsMap_isIso :
    IsIso (globalKernelComponentsMap a b g hover hpoint hgeneric) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  exact Set.range_eq_univ.mpr (globalKernelComponentsMap_surjective a b g hover hpoint hgeneric)

def globalKernelComponentsIso :
    (∐ fun _ : Fin 3 => Spec (CommRingCat.of K)) ≅ GlobalKernel a b g :=
  asIso (globalKernelComponentsMap a b g hover hpoint hgeneric)

@[reassoc] theorem globalKernelComponentsIso_component (i : Fin 3) :
    Sigma.ι (fun _ : Fin 3 => Spec (CommRingCat.of K)) i ≫
      (globalKernelComponentsIso a b g hover hpoint hgeneric).hom =
      globalKernelSection a b g hover hpoint hgeneric i := by
  simp only [globalKernelComponentsIso, asIso_hom, globalKernelComponentsMap, Sigma.ι_desc]

@[reassoc] theorem globalKernelComponentsIso_over :
    (globalKernelComponentsIso a b g hover hpoint hgeneric).hom ≫
      pullback.snd g (yOriginSection (targetCurve a b)) =
    Sigma.desc (fun _ : Fin 3 => 𝟙 (Spec (CommRingCat.of K))) := by
  apply Sigma.hom_ext
  intro i
  rw [globalKernelComponentsIso_component_assoc, Sigma.ι_desc]
  fin_cases i
  · exact globalKernelOriginSection_snd a b g hgeneric
  · exact globalKernelNegativeSection_snd a b g hgeneric
  · exact globalKernelPositiveSection_snd a b g hover hpoint hgeneric

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelComponentsIso
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelComponentsIso_component
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelComponentsIso_over
