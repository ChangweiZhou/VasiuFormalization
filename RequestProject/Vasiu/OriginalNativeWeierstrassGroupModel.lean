import RequestProject.Vasiu.OriginalPointedNativeWeierstrassModel
import RequestProject.Vasiu.OriginalPointedGroupObjectIso
import RequestProject.Vasiu.PointedCarrierIsoActualBaseChange
import RequestProject.Vasiu.SeparatedOfOverBaseCarrierIso
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine group isomorphisms to the independently constructed native
Weierstrass group law, over the actual affine base. Target separatedness is
transferred from the original family through the produced carrier iso. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {T : Scheme.{u}} [IsAffine T] (A : AbelianSchemeCore T)
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_nativeWeierstrassGroupIso_of_pointedCarrierIso
    (W : WeierstrassCurve Γ(T,⊤)) [W.IsElliptic]
    (e : A.carrier ≅ WeierstrassCubic.projectiveScheme W)
    (hover : e.hom ≫ (WeierstrassCubic.structureMorphism W ≫ T.isoSpec.inv) = A.hom)
    (hpoint : A.one ≫ e.hom = T.toSpecΓ ≫ WeierstrassCubic.yOriginSection W) :
    ∃ E : Grp.mk A.toCommGroupSchemeOver.overObj ≅
        Grp.mk ((WeierstrassCubic.projectiveCommGroupScheme W).baseChange T.isoSpec.hom).overObj,
      E.hom.hom.hom.left ≫
        pullback.fst (WeierstrassCubic.structureMorphism W) T.isoSpec.hom = e.hom ∧
      ∀ n : ℕ, A.toCommGroupSchemeOver.mulByN n ≫ E.hom.hom.hom.left =
        E.hom.hom.hom.left ≫
          ((WeierstrassCubic.projectiveCommGroupScheme W).baseChange T.isoSpec.hom).mulByN n := by
  let G := A.toCommGroupSchemeOver
  let H := WeierstrassCubic.projectiveCommGroupScheme W
  have hb : e.hom ≫ H.hom = G.hom ≫ T.isoSpec.hom := by
    have h := congrArg (fun f => f ≫ T.isoSpec.hom) hover
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using! h
  have hp : G.one ≫ e.hom = T.isoSpec.hom ≫ H.one := hpoint
  let d := G.carrierIsoToActualBaseChange H T.isoSpec.hom e
  have hd : d.hom ≫ (H.baseChange T.isoSpec.hom).hom = A.hom :=
    G.carrierIsoToActualBaseChange_over H T.isoSpec.hom e hb
  have hdp : A.one ≫ d.hom = (H.baseChange T.isoSpec.hom).one :=
    G.carrierIsoToActualBaseChange_point H T.isoSpec.hom e hb hp
  letI : IsSeparated (H.baseChange T.isoSpec.hom).hom :=
    isSeparated_of_overBase_carrierIso A.hom _ d hd
  let E := A.pointedGroupObjectIso (H.baseChange T.isoSpec.hom) d hd hdp
  refine ⟨E,?_,?_⟩
  · change (A.pointedGroupObjectIso (H.baseChange T.isoSpec.hom) d hd hdp).hom.hom.hom.left ≫ _ = _
    rw [pointedGroupObjectIso_hom_left]
    exact G.carrierIsoToActualBaseChange_hom_fst H T.isoSpec.hom e
  · intro n
    change A.toCommGroupSchemeOver.mulByN n ≫
        (A.pointedGroupObjectIso (H.baseChange T.isoSpec.hom) d hd hdp).hom.hom.hom.left =
      (A.pointedGroupObjectIso (H.baseChange T.isoSpec.hom) d hd hdp).hom.hom.hom.left ≫ _
    rw [pointedGroupObjectIso_hom_left]
    exact A.pointedMorphism_mulByN (H.baseChange T.isoSpec.hom) d.hom hd hdp n

def HasNativeWeierstrassGroupModel : Prop :=
  ∃ (W : WeierstrassCurve Γ(T,⊤)) (hW : W.IsElliptic),
    letI := hW
    Nonempty (Grp.mk A.toCommGroupSchemeOver.overObj ≅
      Grp.mk ((WeierstrassCubic.projectiveCommGroupScheme W).baseChange T.isoSpec.hom).overObj)

theorem nativeWeierstrassGroupModel_of_pointedNativeModel
    (hmodel : HasPointedNativeWeierstrassModel A) : HasNativeWeierstrassGroupModel A := by
  obtain ⟨W,hW,e,hover,hpoint⟩ := hmodel
  letI := hW
  obtain ⟨E,_,_⟩ := A.exists_nativeWeierstrassGroupIso_of_pointedCarrierIso W e hover hpoint
  exact ⟨W,hW,⟨E⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_nativeWeierstrassGroupIso_of_pointedCarrierIso
#print axioms VasiuICM.AbelianSchemeCore.nativeWeierstrassGroupModel_of_pointedNativeModel
