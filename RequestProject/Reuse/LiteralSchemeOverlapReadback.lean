import RequestProject.Vasiu.ActualLocalizedRefinedGeometry
import RequestProject.Reuse.SameOriginalGroupPatchReadback

/-! Original-source restriction coherence and literal associator readback.
These do not construct any intermediate target group model. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open TwoPatchGroupReflection

@[reassoc] theorem originalRestriction_fst {U S S₀ : Scheme}
    (A : CommGroupSchemeOver U) (u : S ⟶ U) (u₀ : S₀ ⟶ U)
    (α : S ⟶ S₀) (ha : α ≫ u₀ = u) :
    SameOriginalPatch.restrictionMap A u u₀ α ha ≫ pullback.fst A.hom u₀ =
      pullback.fst A.hom u :=
  Readback.targetLiftOfEqMap_fst (Readback.projection A u) α u₀ ha.symm

@[reassoc] theorem originalRestriction_snd {U S S₀ : Scheme}
    (A : CommGroupSchemeOver U) (u : S ⟶ U) (u₀ : S₀ ⟶ U)
    (α : S ⟶ S₀) (ha : α ≫ u₀ = u) :
    SameOriginalPatch.restrictionMap A u u₀ α ha ≫ pullback.snd A.hom u₀ =
      pullback.snd A.hom u ≫ α :=
  Readback.targetLiftOfEqMap_snd (Readback.projection A u) α u₀ ha.symm

/-- Two genuine source restriction legs agree with their actual composite leg. -/
theorem originalRestriction_comp {U S₀ S₁ S₂ : Scheme}
    (A : CommGroupSchemeOver U)
    (u₀ : S₀ ⟶ U) (u₁ : S₁ ⟶ U) (u₂ : S₂ ⟶ U)
    (α : S₀ ⟶ S₁) (β : S₁ ⟶ S₂) (γ : S₀ ⟶ S₂)
    (ha : α ≫ u₁ = u₀) (hb : β ≫ u₂ = u₁) (hc : γ ≫ u₂ = u₀)
    (hγ : α ≫ β = γ) :
    SameOriginalPatch.restrictionMap A u₀ u₁ α ha ≫
      SameOriginalPatch.restrictionMap A u₁ u₂ β hb =
      SameOriginalPatch.restrictionMap A u₀ u₂ γ hc := by
  apply pullback.hom_ext
  · rw [Category.assoc, originalRestriction_fst, originalRestriction_fst,
      originalRestriction_fst]
  · rw [Category.assoc, originalRestriction_snd, ← Category.assoc,
      originalRestriction_snd, originalRestriction_snd, Category.assoc, hγ]

/-- An iterated-pullback map agrees with the direct one once both literal
projections agree. The associator is the existing checked construction. -/
theorem literalAssociator_readback {C E K X W : Scheme}
    (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w)
    (qN : W ⟶ pullback (pullback.snd p b) v) (qD : W ⟶ pullback p w)
    (hx : qN ≫ pullback.fst (pullback.snd p b) v ≫ pullback.fst p b =
      qD ≫ pullback.fst p w)
    (hk : qN ≫ pullback.snd (pullback.snd p b) v = qD ≫ pullback.snd p w) :
    qN ≫ (localizedRefinedModelFullIso p b v w h).hom = qD := by
  apply pullback.hom_ext
  · rw [Category.assoc, localizedRefinedModelFullIso_hom_fst]
    exact hx
  · rw [Category.assoc, localizedRefinedModelFullIso_hom_snd]
    exact hk

end VasiuICM
#print axioms VasiuICM.originalRestriction_comp
#print axioms VasiuICM.literalAssociator_readback
