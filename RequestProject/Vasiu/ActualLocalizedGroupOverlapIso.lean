import RequestProject.Vasiu.ActualLocalizedOverlapIsoDescent
import RequestProject.Vasiu.AbelianSchemeBaseChange
import RequestProject.Reuse.GroupReadbackTargetLiftCartesian

/-! Genuine group overlap iso at an actual localized refinement, reflected
from the SAME original full abelian scheme. No operation law is assumed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection

namespace TwoPatchGroupReflection.Readback
 theorem targetLiftOfEqMap_originalProjection
    {S C E : Scheme} {A : CommGroupSchemeOver S} {G : CommGroupSchemeOver C}
    {w : S ⟶ C} {q : A.carrier ⟶ G.carrier} (r : Readback A G w q)
    (v : S ⟶ E) (b : E ⟶ C) (hw : w = v ≫ b)
    (H : IsPullback q A.hom G.hom w) :
    targetLiftOfEqMap r v b hw = H.isoPullback.hom ≫
      localizedTailPullbackMap w b v hw.symm G.hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, targetLiftOfEqMap_fst, localizedTailPullbackMap,
      pullback.map, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
  · simp only [Category.assoc, targetLiftOfEqMap_snd, localizedTailPullbackMap,
      pullback.map, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc]
end TwoPatchGroupReflection.Readback

variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (j : Under i) (k : Under j.right)

theorem exists_actualLocalized_group_overlap_iso
    (G H : AbelianSchemeCore (Spec (.of (actualLocalizedLaterRing R i s j k))))
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    (qG : A.carrier ⟶ G.carrier) (qH : A.carrier ⟶ H.carrier)
    (rG : Readback A.toCommGroupSchemeOver G.toCommGroupSchemeOver
      (actualLocalizedFullProjection R i s j k) qG)
    (rH : Readback A.toCommGroupSchemeOver H.toCommGroupSchemeOver
      (actualLocalizedFullProjection R i s j k) qH)
    (HG : IsPullback qG A.hom G.hom (actualLocalizedFullProjection R i s j k))
    (HH : IsPullback qH A.hom H.hom (actualLocalizedFullProjection R i s j k)) :
    ∃ l : Under k.right,
      let b := actualLocalizedRefinedProjection R i s j k l
      let v := actualLocalizedFullToRefined R i s j k l
      let hw := (actualLocalizedFullToRefined_projection R i s j k l).symm
      let G' := G.baseChange b
      let H' := H.baseChange b
      let qG' := Readback.targetLiftOfEqMap rG v b hw
      let qH' := Readback.targetLiftOfEqMap rH v b hw
      ∃ e : G'.carrier ≅ H'.carrier,
        qG' ≫ e.hom = qH' ∧ qH' ≫ e.inv = qG' ∧
        ∃ ho : e.hom ≫ H'.hom = G'.hom,
          G'.one ≫ e.hom = H'.one ∧
          G'.inv ≫ e.hom = e.hom ≫ H'.inv ∧
          G'.mul ≫ e.hom = pullback.map G'.hom G'.hom H'.hom H'.hom
            e.hom e.hom (𝟙 _) (by simpa using! ho.symm) (by simpa using! ho.symm) ≫ H'.mul := by
  let w := actualLocalizedFullProjection R i s j k
  let eG : pullback G.hom w ≅ A.carrier := HG.isoPullback.symm
  let eH : pullback H.hom w ≅ A.carrier := HH.isoPullback.symm
  let ef := eG ≪≫ eH.symm
  have hef : ef.hom ≫ pullback.snd H.hom w = pullback.snd G.hom w := by
    simp only [ef, eG, eH, w, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_inv_snd]
  obtain ⟨l,e,her,heo⟩ := exists_actualLocalized_overlap_iso R i s j k G.hom H.hom ef hef
  let b := actualLocalizedRefinedProjection R i s j k l
  let v := actualLocalizedFullToRefined R i s j k l
  let hw := (actualLocalizedFullToRefined_projection R i s j k l).symm
  let G' := G.baseChange b
  let H' := H.baseChange b
  let QG := Readback.targetLiftOfEqMap rG v b hw
  let QH := Readback.targetLiftOfEqMap rH v b hw
  let RG := Readback.targetLiftOfEq rG v b hw
  let RH := Readback.targetLiftOfEq rH v b hw
  have hQG : QG = eG.inv ≫ actualLocalizedRefinedObjectMap R i s j k l G.hom :=
    Readback.targetLiftOfEqMap_originalProjection rG v b hw HG
  have hQH : QH = eH.inv ≫ actualLocalizedRefinedObjectMap R i s j k l H.hom :=
    Readback.targetLiftOfEqMap_originalProjection rH v b hw HH
  have hf : QG ≫ e.hom = QH := by
    rw [hQG, Category.assoc, her, hQH]
    simp only [ef, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  have hg : QH ≫ e.inv = QG := by
    rw [← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨hvf,hvs,hvqc⟩ := actualLocalizedRefinedProjection_fpqc R i s j k l
  letI : Flat v := hvf
  letI : Surjective v := hvs
  letI : Epi v := Flat.epi_of_flat_of_surjective _
  letI : Epi QG := Readback.targetLiftOfEqMap_epi rG v b hw HG
  letI : Epi QH := Readback.targetLiftOfEqMap_epi rH v b hw HH
  letI := Readback.targetLiftOfEqPair_epi rG v b hw HG
  refine ⟨l,e,hf,hg,heo,?_,?_,?_⟩
  · exact TwoPatchGroupReflection.map_one RG RH e.hom hf
  · exact TwoPatchGroupReflection.map_inv RG RH e.hom hf
  · exact TwoPatchGroupReflection.map_mul RG RH e.hom hf

end VasiuICM
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.targetLiftOfEqMap_originalProjection
#print axioms VasiuICM.exists_actualLocalized_group_overlap_iso
