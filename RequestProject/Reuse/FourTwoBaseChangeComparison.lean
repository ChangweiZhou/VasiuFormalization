import RequestProject.Vasiu.ActualLocalizedRefinedGeometry

/- Focused comparison: the literal FOUR-vs-TWO carrier comparison, without
changing any base ring or group structure. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S₀ S₁ S₂ S₃ T U : Scheme}
  (p : X ⟶ S₀) (b₁ : S₁ ⟶ S₀) (b₂ : S₂ ⟶ S₁)
  (b₃ : S₃ ⟶ S₂) (b₄ : U ⟶ S₃) (c₁ : T ⟶ S₀) (c₂ : U ⟶ T)
  (h : ((b₄ ≫ b₃) ≫ b₂) ≫ b₁ = c₂ ≫ c₁)

/-- Collapse four literal pullbacks to the composite ground map. -/
def fourBaseChangeIso :
    pullback (pullback.snd (pullback.snd (pullback.snd p b₁) b₂) b₃) b₄ ≅
      pullback p (c₂ ≫ c₁) :=
  localizedRefinedModelFullIso (pullback.snd (pullback.snd p b₁) b₂) b₃ b₄ (b₄ ≫ b₃) rfl ≪≫
  localizedRefinedModelFullIso (pullback.snd p b₁) b₂ (b₄ ≫ b₃) ((b₄ ≫ b₃) ≫ b₂) rfl ≪≫
  localizedRefinedModelFullIso p b₁ ((b₄ ≫ b₃) ≫ b₂) (c₂ ≫ c₁) h

@[reassoc] theorem fourBaseChangeIso_fst :
    (fourBaseChangeIso p b₁ b₂ b₃ b₄ c₁ c₂ h).hom ≫ pullback.fst p (c₂ ≫ c₁) =
    pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst p b₁ := by
  simp only [fourBaseChangeIso, Iso.trans_hom, Category.assoc,
    localizedRefinedModelFullIso_hom_fst, localizedRefinedModelFullIso_hom_fst_assoc]

@[reassoc] theorem fourBaseChangeIso_snd :
    (fourBaseChangeIso p b₁ b₂ b₃ b₄ c₁ c₂ h).hom ≫ pullback.snd p (c₂ ≫ c₁) =
    pullback.snd (pullback.snd (pullback.snd (pullback.snd p b₁) b₂) b₃) b₄ := by
  simp only [fourBaseChangeIso, Iso.trans_hom, Category.assoc,
    localizedRefinedModelFullIso_hom_snd, localizedRefinedModelFullIso_hom_snd_assoc]

def fourTwoBaseChangeIso :
    pullback (pullback.snd (pullback.snd (pullback.snd p b₁) b₂) b₃) b₄ ≅
      pullback (pullback.snd p c₁) c₂ :=
  fourBaseChangeIso p b₁ b₂ b₃ b₄ c₁ c₂ h ≪≫
    (localizedRefinedModelFullIso p c₁ c₂ (c₂ ≫ c₁) rfl).symm

@[reassoc] theorem fourTwoBaseChangeIso_original :
    (fourTwoBaseChangeIso p b₁ b₂ b₃ b₄ c₁ c₂ h).hom ≫
      pullback.fst (pullback.snd p c₁) c₂ ≫ pullback.fst p c₁ =
    pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst p b₁ := by
  simp only [fourTwoBaseChangeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change (fourBaseChangeIso p b₁ b₂ b₃ b₄ c₁ c₂ h).hom ≫
    (pullbackLeftPullbackSndIso p c₁ c₂).inv ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
  rw [pullbackLeftPullbackSndIso_inv_fst, fourBaseChangeIso_fst]

@[reassoc] theorem fourTwoBaseChangeIso_ground :
    (fourTwoBaseChangeIso p b₁ b₂ b₃ b₄ c₁ c₂ h).hom ≫
      pullback.snd (pullback.snd p c₁) c₂ =
    pullback.snd (pullback.snd (pullback.snd (pullback.snd p b₁) b₂) b₃) b₄ := by
  simp only [fourTwoBaseChangeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change (fourBaseChangeIso p b₁ b₂ b₃ b₄ c₁ c₂ h).hom ≫
    (pullbackLeftPullbackSndIso p c₁ c₂).inv ≫ pullback.snd _ _ = _
  rw [pullbackLeftPullbackSndIso_inv_snd_snd, fourBaseChangeIso_snd]

/-- Original source-map readback requires only its actual two projections. -/
theorem fourTwoBaseChangeIso_readback {Y : Scheme}
    (q₄ : Y ⟶ pullback (pullback.snd (pullback.snd (pullback.snd p b₁) b₂) b₃) b₄)
    (q₂ : Y ⟶ pullback (pullback.snd p c₁) c₂)
    (hx : q₄ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst p b₁ =
      q₂ ≫ pullback.fst _ _ ≫ pullback.fst p c₁)
    (hu : q₄ ≫ pullback.snd _ _ = q₂ ≫ pullback.snd _ _) :
    q₄ ≫ (fourTwoBaseChangeIso p b₁ b₂ b₃ b₄ c₁ c₂ h).hom = q₂ := by
  apply (cancel_mono (localizedRefinedModelFullIso p c₁ c₂ (c₂ ≫ c₁) rfl).hom).mp
  apply pullback.hom_ext
  · simp only [Category.assoc, localizedRefinedModelFullIso_hom_fst,
      fourTwoBaseChangeIso_original]
    exact hx
  · simp only [Category.assoc, localizedRefinedModelFullIso_hom_snd,
      fourTwoBaseChangeIso_ground]
    exact hu
end VasiuICM
#print axioms VasiuICM.fourTwoBaseChangeIso
#print axioms VasiuICM.fourTwoBaseChangeIso_readback
