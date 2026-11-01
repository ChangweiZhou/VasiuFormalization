import RequestProject.Vasiu.ActualLocalizedHomFamily

/-! Two fixed-target maps descend to ONE original actual tail object.
This is the common-refinement step for an overlap isomorphism; it does not
assume or yet assert any inverse identities. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (j : Under i) (k : Under j.right)

theorem exists_actualLocalized_twoMaps_common_originalTail
    {X Y : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    (q : Y ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact q] [QuasiSeparated q] [LocallyOfFinitePresentation q]
    (a : pullback p (actualLocalizedFullProjection R i s j k) ⟶ Y)
    (b : pullback q (actualLocalizedFullProjection R i s j k) ⟶ X)
    (ha : a ≫ q = pullback.fst _ _ ≫ p)
    (hb : b ≫ p = pullback.fst _ _ ≫ q) :
    ∃ m : (Under k.right)ᵒᵖ,
      ∃ (g : actualTailBaseChangeObj (p ≫ actualLocalizedGroundInclusion R i s j k) m ⟶ Y)
        (h : actualTailBaseChangeObj (q ≫ actualLocalizedGroundInclusion R i s j k) m ⟶ X),
        (actualLocalizedHomFullIso R i s j k p).hom ≫
          actualTailBaseChangeProjection (p ≫ actualLocalizedGroundInclusion R i s j k) m ≫ g = a ∧
        (actualLocalizedHomFullIso R i s j k q).hom ≫
          actualTailBaseChangeProjection (q ≫ actualLocalizedGroundInclusion R i s j k) m ≫ h = b ∧
        g ≫ q = pullback.fst _ _ ≫ p ∧ h ≫ p = pullback.fst _ _ ≫ q := by
  classical
  obtain ⟨m₁,g₁,hr₁,ho₁⟩ := exists_actualLocalized_originalTail_morphism_family
    R i s j k (fun _ : Unit => X) (fun _ => p) q (fun _ => a) (fun _ => ha)
  obtain ⟨m₂,g₂,hr₂,ho₂⟩ := exists_actualLocalized_originalTail_morphism_family
    R i s j k (fun _ : Unit => Y) (fun _ => q) p (fun _ => b) (fun _ => hb)
  obtain ⟨m,hm⟩ := IsCofiltered.inf_objs_exists ({m₁,m₂} : Finset (Under k.right)ᵒᵖ)
  let t₁ : m ⟶ m₁ := (hm (by simp)).some
  let t₂ : m ⟶ m₂ := (hm (by simp)).some
  let P := p ≫ actualLocalizedGroundInclusion R i s j k
  let Q := q ≫ actualLocalizedGroundInclusion R i s j k
  let g := actualTailBaseChangeTransition P t₁ ≫ g₁ ()
  let h := actualTailBaseChangeTransition Q t₂ ≫ g₂ ()
  have hw₁ : actualTailBaseChangeProjection P m ≫ actualTailBaseChangeTransition P t₁ =
      actualTailBaseChangeProjection P m₁ := (actualTailBaseChangeCone P).w t₁
  have hw₂ : actualTailBaseChangeProjection Q m ≫ actualTailBaseChangeTransition Q t₂ =
      actualTailBaseChangeProjection Q m₂ := (actualTailBaseChangeCone Q).w t₂
  refine ⟨m,g,h,?_,?_,?_,?_⟩
  · dsimp only [g]
    rw [← Category.assoc (actualTailBaseChangeProjection P m), hw₁]
    exact hr₁ ()
  · dsimp only [h]
    rw [← Category.assoc (actualTailBaseChangeProjection Q m), hw₂]
    exact hr₂ ()
  · dsimp only [g]
    rw [Category.assoc, ho₁ (), actualTailBaseChangeTransition_fst_assoc]
  · dsimp only [h]
    rw [Category.assoc, ho₂ (), actualTailBaseChangeTransition_fst_assoc]

end VasiuICM
#print axioms VasiuICM.exists_actualLocalized_twoMaps_common_originalTail
