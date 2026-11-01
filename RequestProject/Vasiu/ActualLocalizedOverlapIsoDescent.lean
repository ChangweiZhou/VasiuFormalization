import RequestProject.Vasiu.ActualLocalizedOverlapIsoInputs
import RequestProject.Vasiu.ActualLocalizedTwoMapsCommonTail
import RequestProject.Vasiu.ActualLocalizedRefinedHomFamily
import RequestProject.Vasiu.ActualLocalizedRefinedGeometry
import RequestProject.Reuse.TwoPatchPullbackIsoPackaging

/-! One actual localized refinement carries a genuine overlap isomorphism.
The common stage, inverse identities and epi certificates are produced. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (j : Under i) (k : Under j.right)

/-- The two restrictions to the actual full overlap determine a descended iso. -/
theorem exists_actualLocalized_overlap_iso
    {X Y : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    (q : Y ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact q] [QuasiSeparated q] [LocallyOfFinitePresentation q]
    (e : pullback p (actualLocalizedFullProjection R i s j k) ≅
      pullback q (actualLocalizedFullProjection R i s j k))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ l : Under k.right,
      ∃ eL : pullback p (actualLocalizedRefinedProjection R i s j k l) ≅
          pullback q (actualLocalizedRefinedProjection R i s j k l),
        actualLocalizedRefinedObjectMap R i s j k l p ≫ eL.hom =
          e.hom ≫ actualLocalizedRefinedObjectMap R i s j k l q ∧
        eL.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  let w := actualLocalizedFullProjection R i s j k
  have hei : e.inv ≫ pullback.snd p w = pullback.snd q w := by
    rw [← he, Iso.inv_hom_id_assoc]
  have ha : (e.hom ≫ pullback.fst q w) ≫ q = pullback.fst p w ≫ p := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, he, ← pullback.condition]
  have hb : (e.inv ≫ pullback.fst p w) ≫ p = pullback.fst q w ≫ q := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hei, ← pullback.condition]
  obtain ⟨m,g,h,hgr,hhr,hgo,hho⟩ := exists_actualLocalized_twoMaps_common_originalTail
    R i s j k p q (e.hom ≫ pullback.fst q w) (e.inv ≫ pullback.fst p w) ha hb
  let l := m.unop
  let b := actualLocalizedRefinedProjection R i s j k l
  let v := actualLocalizedFullToRefined R i s j k l
  let PX := actualLocalizedRefinedObjectMap R i s j k l p
  let PY := actualLocalizedRefinedObjectMap R i s j k l q
  let gL := (actualLocalizedRefinedObjectIso R i s j k l p).hom ≫ g
  let hL := (actualLocalizedRefinedObjectIso R i s j k l q).hom ≫ h
  have hgL : gL ≫ q = pullback.fst p b ≫ p := by
    dsimp only [gL, actualLocalizedRefinedObjectIso]
    rw [Category.assoc, hgo, localizedObjectBaseChangeIso_fst_assoc]
  have hhL : hL ≫ p = pullback.fst q b ≫ q := by
    dsimp only [hL, actualLocalizedRefinedObjectIso]
    rw [Category.assoc, hho, localizedObjectBaseChangeIso_fst_assoc]
  have hrG : PX ≫ gL = e.hom ≫ pullback.fst q w :=
    actualLocalizedFixedMap_transport_readback R i s j k l p g _ hgr
  have hrH : PY ≫ hL = e.inv ≫ pullback.fst p w :=
    actualLocalizedFixedMap_transport_readback R i s j k l q h _ hhr
  have hXf : PX ≫ pullback.fst p b = pullback.fst p w := by
    simp only [PX, b, w, v, actualLocalizedRefinedObjectMap, localizedTailPullbackMap, pullback.map, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  have hYf : PY ≫ pullback.fst q b = pullback.fst q w := by
    simp only [PY, b, w, v, actualLocalizedRefinedObjectMap, localizedTailPullbackMap, pullback.map, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  have hXs : PX ≫ pullback.snd p b = pullback.snd p w ≫ v := by
    simp only [PX, b, w, v, actualLocalizedRefinedObjectMap, localizedTailPullbackMap, pullback.map, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  have hYs : PY ≫ pullback.snd q b = pullback.snd q w ≫ v := by
    simp only [PY, b, w, v, actualLocalizedRefinedObjectMap, localizedTailPullbackMap, pullback.map, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  letI : Epi PX := actualLocalizedRefinedObjectMap_epi R i s j k l p
  letI : Epi PY := actualLocalizedRefinedObjectMap_epi R i s j k l q
  let eL : pullback p b ≅ pullback q b := twoPatchPullbackIso p q b w v PX PY hXf hXs hYf hYs e he gL hL hgL hhL hrG hrH
  refine ⟨l,eL,?_,?_⟩
  · change PX ≫ twoPatchLiftForward p q b gL hgL = e.hom ≫ PY
    exact twoPatchLiftForward_full p q b w v PX PY hXs hYf hYs e he gL hgL hrG
  · change twoPatchLiftForward p q b gL hgL ≫ pullback.snd q b = pullback.snd p b
    exact pullback.lift_snd ..

end VasiuICM
#print axioms VasiuICM.exists_actualLocalized_overlap_iso
