import RequestProject.Vasiu.ActualLocalizedRefinedFullScalars
import RequestProject.Vasiu.OriginalActualStageProjectionFpqc
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/- Literal localized refinement geometry; the full base is
always the original K. No connectedness or abelian-extension assertion. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Iterated base change with an explicitly identified composite ground map. -/
def localizedRefinedModelFullIso {C E K X : Scheme}
    (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w) :
    pullback (pullback.snd p b) v ≅ pullback p w := by
  subst w
  exact pullbackLeftPullbackSndIso p b v

@[reassoc] theorem localizedRefinedModelFullIso_hom_fst {C E K X : Scheme}
    (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w) :
    (localizedRefinedModelFullIso p b v w h).hom ≫ pullback.fst p w =
      pullback.fst (pullback.snd p b) v ≫ pullback.fst p b := by
  subst w
  exact pullbackLeftPullbackSndIso_hom_fst p b v

@[reassoc] theorem localizedRefinedModelFullIso_hom_snd {C E K X : Scheme}
    (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w) :
    (localizedRefinedModelFullIso p b v w h).hom ≫ pullback.snd p w =
      pullback.snd (pullback.snd p b) v := by
  subst w
  exact pullbackLeftPullbackSndIso_hom_snd p b v

/-- The projection to the refined model is the canonical map of pullbacks. -/
theorem localizedRefinedModelFullIso_inv_fst {C E K X : Scheme}
    (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w) :
    (localizedRefinedModelFullIso p b v w h).inv ≫ pullback.fst (pullback.snd p b) v =
      pullback.map p w p b (𝟙 X) v (𝟙 C) (by simp) (by simpa using! h.symm) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id]
    subst w
    exact pullbackLeftPullbackSndIso_inv_fst p b v
  · simp only [Category.assoc, pullback.map, pullback.lift_snd]
    subst w
    exact pullbackLeftPullbackSndIso_inv_fst_snd p b v

/-- Thus the original-to-stage map retains the given original identification. -/
theorem localizedRefinedModel_originalMap {C E K X Y : Scheme}
    (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w)
    (e : pullback p w ≅ Y) :
    ((localizedRefinedModelFullIso p b v w h) ≪≫ e).inv ≫ pullback.fst (pullback.snd p b) v =
      e.inv ≫ pullback.map p w p b (𝟙 X) v (𝟙 C) (by simp) (by simpa using! h.symm) := by
  simp only [Iso.trans_inv, Category.assoc, localizedRefinedModelFullIso_inv_fst]

namespace StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
    (j : Under i) (k : Under j.right) (l : Under k.right)

def actualLocalizedRefinedStageGeometryMap :
    Spec (.of (actualLocalizedRefinedRing R i s j k l)) ⟶
      Spec (.of (actualLocalizedLaterRing R i s j k)) :=
  Spec.map (CommRingCat.ofHom
    (actualLocalizedLaterMap R j.right (actualLocalizedRebasedElement R i s j) k l))

def actualLocalizedRefinedFullGeometryMap :
    Spec (.of (actualLocalizedFullRing R i s)) ⟶
      Spec (.of (actualLocalizedRefinedRing R i s j k l)) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedRefinedToFull R i s j k l))

theorem actualLocalizedRefinedFullGeometryMap_comp :
    actualLocalizedRefinedFullGeometryMap R i s j k l ≫ actualLocalizedRefinedStageGeometryMap R i s j k l =
      Spec.map (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k)) := by
  have h := congrArg (fun f : actualLocalizedLaterRing R i s j k →+* actualLocalizedFullRing R i s =>
    Spec.map (CommRingCat.ofHom f)) (actualLocalizedRefinedToFull_comp R i s j k l)
  change Spec.map (CommRingCat.ofHom
    (actualLocalizedLaterMap R j.right (actualLocalizedRebasedElement R i s j) k l) ≫
      CommRingCat.ofHom (actualLocalizedRefinedToFull R i s j k l)) = _ at h
  rw [Spec.map_comp] at h
  exact h

theorem actualLocalizedRefinedProjection_fpqc :
    Flat (actualLocalizedRefinedFullGeometryMap R i s j k l) ∧
      Surjective (actualLocalizedRefinedFullGeometryMap R i s j k l) ∧
        QuasiCompact (actualLocalizedRefinedFullGeometryMap R i s j k l) := by
  have H := actualLocalizedRefinedFull_isPullback R i s j k l
  have h := originalPrescribedLimitProjection_fpqc R l.right
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) H h.1,
    MorphismProperty.of_isPullback (P := @Surjective) H h.2.1,
    MorphismProperty.of_isPullback (P := @QuasiCompact) H h.2.2⟩

/-- Exact model comparison over the original K, with no rebased full object. -/
def actualLocalizedRefinedModelFullIso {X : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k))) :
    pullback (pullback.snd p (actualLocalizedRefinedStageGeometryMap R i s j k l))
      (actualLocalizedRefinedFullGeometryMap R i s j k l) ≅
    pullback p (Spec.map (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k))) :=
  localizedRefinedModelFullIso p
    (actualLocalizedRefinedStageGeometryMap R i s j k l)
    (actualLocalizedRefinedFullGeometryMap R i s j k l)
    (Spec.map (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k)))
    (actualLocalizedRefinedFullGeometryMap_comp R i s j k l)

/-- Proper and smooth geometry is inherited at the SAME refinement. -/
theorem actualLocalizedRefinedModel_geometry {X : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k))) [IsProper p] [Smooth p] :
    IsProper (pullback.snd p (actualLocalizedRefinedStageGeometryMap R i s j k l)) ∧
      Smooth (pullback.snd p (actualLocalizedRefinedStageGeometryMap R i s j k l)) := by
  exact ⟨inferInstance, inferInstance⟩

end StandardModularUniversalProjectiveCurve
end VasiuICM
#print axioms VasiuICM.localizedRefinedModelFullIso_inv_fst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedRefinedProjection_fpqc
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedRefinedModel_geometry
