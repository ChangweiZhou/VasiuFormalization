import RequestProject.Vasiu.SectionBaseChangeLiftIteration

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Restrict an actual local Cartesian comparison to a direct original
base change, with every original section retained. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T U Y Z : Scheme.{u}} (p : X ⟶ S) (a : T ⟶ S) (k : U ⟶ T)
    (f : pullback p a ⟶ Y)

def originalCartesianMapRestriction : pullback p (k ≫ a) ⟶ Y :=
  (iteratedTargetPullbackIso p a k).inv ≫ pullback.fst (pullback.snd p a) k ≫ f

theorem iteratedTargetPullbackIso_inv_snd :
    (iteratedTargetPullbackIso p a k).inv ≫ pullback.snd (pullback.snd p a) k =
      pullback.snd p (k ≫ a) := by
  apply (cancel_epi (iteratedTargetPullbackIso p a k).hom).mp
  rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp,iteratedTargetPullbackIso_hom_snd]

theorem originalCartesianMapRestriction_isPullback
    (q : Y ⟶ Z) (t : T ⟶ Z)
    (H : IsPullback f (pullback.snd p a) q t) :
    IsPullback (originalCartesianMapRestriction p a k f) (pullback.snd p (k ≫ a)) q (k ≫ t) := by
  have HK := (IsPullback.of_hasPullback (pullback.snd p a) k).paste_horiz H
  apply HK.of_iso' (iteratedTargetPullbackIso p a k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.symm_hom,Iso.refl_hom,Category.comp_id,originalCartesianMapRestriction]
  · simpa only [Iso.symm_hom,Iso.refl_hom,Category.comp_id] using!
      iteratedTargetPullbackIso_inv_snd p a k
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]

theorem originalCartesianMapRestriction_section
    (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) (t : T ⟶ Y)
    (hf : sectionBaseChangeLift p s hs a ≫ f = t) :
    sectionBaseChangeLift p s hs (k ≫ a) ≫ originalCartesianMapRestriction p a k f = k ≫ t := by
  dsimp only [originalCartesianMapRestriction]
  rw [← Category.assoc,sectionBaseChangeLift_iterated_inv,
    ← Category.assoc,sectionBaseChangeLift_fst,Category.assoc,hf]

end VasiuICM
#print axioms VasiuICM.originalCartesianMapRestriction_isPullback
#print axioms VasiuICM.originalCartesianMapRestriction_section
