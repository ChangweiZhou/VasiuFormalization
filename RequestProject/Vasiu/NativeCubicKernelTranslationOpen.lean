import RequestProject.Vasiu.NativeCubicTraceKernelOpenChart
import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant
import RequestProject.Vasiu.WeierstrassCubicFieldPointClassification
import RequestProject.Vasiu.FiniteGeometricFieldSchemePoints

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Translate the actual open identity chart in the SCHEME kernel.
No reducedness or geometric point-cardinality inference is used. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] [DecidableEq K]
  (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic]
  (g : projectiveScheme W ⟶ projectiveScheme V)
  (hover : g ≫ structureMorphism V = structureMorphism W)
  [IsMonHom (Over.homMk g hover : (projectiveCommGroupScheme W).overObj ⟶
    (projectiveCommGroupScheme V).overObj)]

include hover in
 theorem affinePointTranslation_comp_of_killed (Q : W.toAffine.Point)
    (hQ : (affinePointToSection W Q).val ≫ g = yOriginSection V) :
    (affinePointTranslationIso W Q).hom ≫ g = g := by
  let F : (projectiveCommGroupScheme W).overObj ⟶ (projectiveCommGroupScheme V).overObj :=
    Over.homMk g hover
  letI : IsMonHom F := inferInstanceAs (IsMonHom
    (Over.homMk g hover : (projectiveCommGroupScheme W).overObj ⟶
      (projectiveCommGroupScheme V).overObj))
  have hk : schemeHomOverToOverHom (affinePointToSection W Q) ≫ F = 1 := by
    apply Over.OverMorphism.ext
    exact hQ
  exact CommGroupSchemeOver.sectionTranslation_comp_of_killed
    (projectiveCommGroupScheme W) (projectiveCommGroupScheme V) F
      (affinePointToSection W Q) hk

 def nativeKernelPointTranslation (Q : W.toAffine.Point)
    (hQ : (affinePointToSection W Q).val ≫ g = yOriginSection V) :
    pullback g (yOriginSection V) ≅ pullback g (yOriginSection V) :=
  asIso (pullback.map g (yOriginSection V) g (yOriginSection V)
    (affinePointTranslationIso W Q).hom (𝟙 _) (𝟙 _)
    (by simpa using! (affinePointTranslation_comp_of_killed W V g hover Q hQ).symm)
    (by simp))

 @[reassoc] theorem nativeKernelPointTranslation_fst (Q : W.toAffine.Point)
    (hQ : (affinePointToSection W Q).val ≫ g = yOriginSection V) :
    (nativeKernelPointTranslation W V g hover Q hQ).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (affinePointTranslationIso W Q).hom := by
  simp only [nativeKernelPointTranslation, asIso_hom, pullback.map, pullback.lift_fst]

 @[reassoc] theorem nativeKernelPointTranslation_snd (Q : W.toAffine.Point)
    (hQ : (affinePointToSection W Q).val ≫ g = yOriginSection V) :
    (nativeKernelPointTranslation W V g hover Q hQ).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ := by
  simp only [nativeKernelPointTranslation, asIso_hom, pullback.map, pullback.lift_snd, Category.comp_id]

theorem nativeKernel_originChart_over
    (horigin : yOriginSection W ≫ g = yOriginSection V)
    (c : Spec (CommRingCat.of K) ⟶ pullback g (yOriginSection V))
    (hc : c ≫ pullback.fst _ _ = yOriginSection W) :
    c ≫ pullback.snd _ _ = 𝟙 _ := by
  letI : Mono (yOriginSection V) := mono_of_mono_fac (yOriginSection_over V)
  apply (cancel_mono (yOriginSection V)).mp
  calc
    (c ≫ pullback.snd _ _) ≫ yOriginSection V =
        (c ≫ pullback.fst _ _) ≫ g := by rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    _ = yOriginSection V := by rw [hc,horigin]
    _ = (𝟙 _) ≫ yOriginSection V := (Category.id_comp _).symm

include hover in
/-- Every ACTUAL kernel section is a translate of the open identity chart.
The conclusion concerns the original scheme kernel, including its local rings. -/
theorem nativeKernelSection_isOpen_of_identityChart
    (c : Spec (CommRingCat.of K) ⟶ pullback g (yOriginSection V))
    [IsOpenImmersion c]
    (hc : c ≫ pullback.fst _ _ = yOriginSection W)
    (hcbase : c ≫ pullback.snd _ _ = 𝟙 _)
    (p : Spec (CommRingCat.of K) ⟶ pullback g (yOriginSection V))
    (hp : p ≫ pullback.snd _ _ = 𝟙 _) : IsOpenImmersion p := by
  have hps : (p ≫ pullback.fst g (yOriginSection V)) ≫ structureMorphism W = 𝟙 _ := by
    calc
      (p ≫ pullback.fst _ _) ≫ structureMorphism W =
          p ≫ pullback.fst _ _ ≫ g ≫ structureMorphism V := by rw [hover,Category.assoc]
      _ = (p ≫ pullback.snd _ _) ≫ yOriginSection V ≫ structureMorphism V := by
        rw [← Category.assoc (pullback.fst _ _) g, pullback.condition]
        simp only [Category.assoc]
      _ = 𝟙 _ := by rw [hp,Category.id_comp,yOriginSection_over]
  obtain ⟨Q,hQ⟩ := affinePointToSection_surjective W ⟨p ≫ pullback.fst _ _,hps⟩
  have hQval : (affinePointToSection W Q).val = p ≫ pullback.fst _ _ := congrArg Subtype.val hQ
  have hk : (affinePointToSection W Q).val ≫ g = yOriginSection V := by
    rw [hQval,Category.assoc,pullback.condition,← Category.assoc,hp,Category.id_comp]
  have he : c ≫ (nativeKernelPointTranslation W V g hover Q hk).hom = p := by
    apply pullback.hom_ext
    · rw [Category.assoc,nativeKernelPointTranslation_fst,← Category.assoc,hc]
      have h := affinePointTranslationIso_on_point W Q 0
      simpa only [affinePointToSection_zero,zero_add] using! h.trans hQval
    · rw [Category.assoc,nativeKernelPointTranslation_snd,hcbase,hp]
  rw [← he]
  infer_instance
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeKernelSection_isOpen_of_identityChart
#print axioms VasiuICM.WeierstrassCubic.nativeKernelPointTranslation
