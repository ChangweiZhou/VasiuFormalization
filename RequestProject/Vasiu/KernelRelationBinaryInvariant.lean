import RequestProject.Vasiu.KernelRelationTranslationOpenCover

/-! Scheme-theoretic binary congruence from an actual kernel graph cover.
The displayed two-label invariance of the binary map is explicit here; the
native group-operation application must produce it from the group laws and
quotient translation invariance, rather than assume a descended operation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {S X Y Z T : Scheme} (p : X ⟶ S) (q : X ⟶ Y)
variable {I : Type} (a : I → (X ⟶ X)) (ha : ∀ i, a i ≫ p = p)
variable (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)
variable [IsIso (Sigma.desc l)]

def kernelBinaryAction (i j : I) : pullback p p ⟶ pullback p p :=
  pullback.map p p p p (a i) (a j) (𝟙 S)
    ((Category.comp_id _).trans (ha i).symm)
    ((Category.comp_id _).trans (ha j).symm)

include hf hs in
theorem kernelRelation_binary_congruence (m : pullback p p ⟶ Z)
    (hm : ∀ i j, kernelBinaryAction p a ha i j ≫ m = m)
    (f₁ f₂ g₁ g₂ : T ⟶ X)
    (hfp : f₁ ≫ p = f₂ ≫ p) (hgp : g₁ ≫ p = g₂ ≫ p)
    (h₁ : f₁ ≫ q = g₁ ≫ q) (h₂ : f₂ ≫ q = g₂ ≫ q) :
    pullback.lift f₁ f₂ hfp ≫ m = pullback.lift g₁ g₂ hgp ≫ m := by
  let C := kernelRelationTranslationOpenCover q l f₁ g₁ h₁
  apply C.hom_ext
  intro i
  have h₂i : (C.f i ≫ f₂) ≫ q = (C.f i ≫ g₂) ≫ q := by
    simpa only [Category.assoc] using! congrArg (C.f i ≫ ·) h₂
  let D := kernelRelationTranslationOpenCover q l (C.f i ≫ f₂) (C.f i ≫ g₂) h₂i
  apply D.hom_ext
  intro j
  let c := D.f j ≫ C.f i
  have hc₁ : c ≫ g₁ = (c ≫ f₁) ≫ a i := by
    have hfirst := kernelRelationTranslationOpenCover_fst q l hf f₁ g₁ h₁ i
    have hsecond := kernelRelationTranslationOpenCover_snd q a l hs f₁ g₁ h₁ i
    have hr : C.f i ≫ g₁ = (C.f i ≫ f₁) ≫ a i := by
      change _ = _ at hfirst hsecond
      rw [hfirst]
      exact hsecond
    simpa only [c,Category.assoc] using! congrArg (D.f j ≫ ·) hr
  have hc₂ : c ≫ g₂ = (c ≫ f₂) ≫ a j := by
    have hfirst := kernelRelationTranslationOpenCover_fst q l hf
      (C.f i ≫ f₂) (C.f i ≫ g₂) h₂i j
    have hsecond := kernelRelationTranslationOpenCover_snd q a l hs
      (C.f i ≫ f₂) (C.f i ≫ g₂) h₂i j
    have hr : D.f j ≫ (C.f i ≫ g₂) = (D.f j ≫ (C.f i ≫ f₂)) ≫ a j := by
      change _ = _ at hfirst hsecond
      rw [hfirst]
      exact hsecond
    simpa only [c,Category.assoc] using! hr
  have hpair : c ≫ pullback.lift g₁ g₂ hgp =
      (c ≫ pullback.lift f₁ f₂ hfp) ≫ kernelBinaryAction p a ha i j := by
    apply pullback.hom_ext
    · simpa only [kernelBinaryAction,pullback.map,Category.assoc,
        pullback.lift_fst,pullback.lift_fst_assoc] using hc₁
    · simpa only [kernelBinaryAction,pullback.map,Category.assoc,
        pullback.lift_snd,pullback.lift_snd_assoc] using hc₂
  have hfinal : (c ≫ pullback.lift f₁ f₂ hfp) ≫ m =
      (c ≫ pullback.lift g₁ g₂ hgp) ≫ m := by
    rw [hpair]
    simp only [Category.assoc,hm]
  simpa only [c,Category.assoc] using! hfinal

end VasiuICM
#print axioms VasiuICM.kernelRelation_binary_congruence
