import RequestProject.Vasiu.NativeCubicKernelTranslationOpen
import RequestProject.Vasiu.FiniteGeometricFieldOpenLabeledScheme

/-! Literal native kernel coproduct from a PRODUCED open identity chart,
translations and field-section coverage. No étaleness assumption. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
  (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic]
  (g : projectiveScheme W ⟶ projectiveScheme V)
  (hover : g ≫ structureMorphism V = structureMorphism W)
  [IsMonHom (Over.homMk g hover : (projectiveCommGroupScheme W).overObj ⟶
    (projectiveCommGroupScheme V).overObj)]

 def nativeKernelLabelSection (Q : W.toAffine.Point)
    (hQ : (affinePointToSection W Q).val ≫ g = yOriginSection V) :
    Spec (CommRingCat.of K) ⟶ pullback g (yOriginSection V) :=
  pullback.lift (affinePointToSection W Q).val (𝟙 _) (by simpa using! hQ)

 @[reassoc] theorem nativeKernelLabelSection_fst (Q : W.toAffine.Point)
    (hQ : (affinePointToSection W Q).val ≫ g = yOriginSection V) :
    nativeKernelLabelSection W V g Q hQ ≫ pullback.fst _ _ = (affinePointToSection W Q).val :=
  pullback.lift_fst _ _ _

 @[reassoc] theorem nativeKernelLabelSection_snd (Q : W.toAffine.Point)
    (hQ : (affinePointToSection W Q).val ≫ g = yOriginSection V) :
    nativeKernelLabelSection W V g Q hQ ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

include hover in
/-- Scheme-theoretic label decomposition of the ORIGINAL kernel. The only
local geometric input is an actual open identity chart; the period producer
constructs it by the C-localization and mapped-origin-ideal calculation. -/
theorem nativeKernel_openLabels_isIso [IsFinite g]
    (horigin : yOriginSection W ≫ g = yOriginSection V)
    (c : Spec (CommRingCat.of K) ⟶ pullback g (yOriginSection V)) [IsOpenImmersion c]
    (hc : c ≫ pullback.fst _ _ = yOriginSection W)
    {Index : Type} (Q : Index → W.toAffine.Point)
    (hQ : ∀ i, (affinePointToSection W (Q i)).val ≫ g = yOriginSection V)
    (hinj : Function.Injective Q)
    (hspan : ∀ P : W.toAffine.Point,
      (affinePointToSection W P).val ≫ g = yOriginSection V → ∃ i, Q i = P) :
    IsIso (Sigma.desc (fun i => nativeKernelLabelSection W V g (Q i) (hQ i))) := by
  let l := fun i => nativeKernelLabelSection W V g (Q i) (hQ i)
  have hl (i : Index) : l i ≫ pullback.snd g (yOriginSection V) = 𝟙 _ :=
    nativeKernelLabelSection_snd W V g (Q i) (hQ i)
  have hcbase : c ≫ pullback.snd _ _ = 𝟙 _ := nativeKernel_originChart_over W V g horigin c hc
  letI : ∀ i, IsOpenImmersion (l i) := fun i =>
    nativeKernelSection_isOpen_of_identityChart W V g hover c hc hcbase (l i) (hl i)
  apply finiteGeometricField_openLabels_isIso (pullback.snd g (yOriginSection V)) l hl
  · intro i j hij
    apply hinj
    apply affinePointToSection_injective W
    apply Subtype.ext
    have h := congrArg (fun r => r ≫ pullback.fst g (yOriginSection V)) hij
    simpa only [l,nativeKernelLabelSection_fst] using! h
  · intro p hp
    have hps : (p ≫ pullback.fst g (yOriginSection V)) ≫ structureMorphism W = 𝟙 _ := by
      calc
        (p ≫ pullback.fst _ _) ≫ structureMorphism W =
            p ≫ pullback.fst _ _ ≫ g ≫ structureMorphism V := by rw [hover,Category.assoc]
        _ = (p ≫ pullback.snd _ _) ≫ yOriginSection V ≫ structureMorphism V := by
          rw [← Category.assoc (pullback.fst _ _) g, pullback.condition]
          simp only [Category.assoc]
        _ = 𝟙 _ := by rw [hp,Category.id_comp,yOriginSection_over]
    obtain ⟨P,hP⟩ := affinePointToSection_surjective W ⟨p ≫ pullback.fst _ _,hps⟩
    have hPval : (affinePointToSection W P).val = p ≫ pullback.fst _ _ := congrArg Subtype.val hP
    have hk : (affinePointToSection W P).val ≫ g = yOriginSection V := by
      rw [hPval,Category.assoc,pullback.condition,← Category.assoc,hp,Category.id_comp]
    obtain ⟨i,hi⟩ := hspan P hk
    refine ⟨i,?_⟩
    apply pullback.hom_ext
    · rw [nativeKernelLabelSection_fst,hi,hPval]
    · exact (hl i).trans hp.symm
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeKernel_openLabels_isIso
