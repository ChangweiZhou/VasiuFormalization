import RequestProject.Reuse.GroupReadbackTargetLiftCartesian
import RequestProject.Vasiu.ActualLocalizedRefinedGeometry
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection.Readback

/-- No new associator: retain the checked literal nested-pullback comparison. -/
 theorem targetLift_associator_readback
    {S C E K : Scheme} (A : CommGroupSchemeOver S) (G : CommGroupSchemeOver C)
    (d : S ⟶ C) (q : A.carrier ⟶ G.carrier) (r : Readback A G d q)
    (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w)
    (t : S ⟶ K) (hd : d = t ≫ w) :
    let h0 : d = (t ≫ v) ≫ b := by rw [Category.assoc,h]; exact hd
    targetLiftOfEqMap (targetLiftOfEq r (t ≫ v) b h0) t v rfl ≫
      (localizedRefinedModelFullIso G.hom b v w h).hom =
    targetLiftOfEqMap r t w hd := by
  dsimp only
  let h0 : d = (t ≫ v) ≫ b := by rw [Category.assoc,h]; exact hd
  let r0 := targetLiftOfEq r (t ≫ v) b h0
  have hnF := targetLiftOfEqMap_fst r0 t v rfl
  have hnS := targetLiftOfEqMap_snd r0 t v rfl
  have h0F := targetLiftOfEqMap_fst r (t ≫ v) b h0
  have hdF := targetLiftOfEqMap_fst r t w hd
  have hdS := targetLiftOfEqMap_snd r t w hd
  apply pullback.hom_ext
  · rw [Category.assoc, localizedRefinedModelFullIso_hom_fst, ← Category.assoc]
    change (targetLiftOfEqMap r0 t v rfl ≫ pullback.fst (G.baseChange b).hom v) ≫
      pullback.fst G.hom b = targetLiftOfEqMap r t w hd ≫ pullback.fst G.hom w
    exact (congrArg (fun f => f ≫ pullback.fst G.hom b) hnF).trans
      (h0F.trans hdF.symm)
  · rw [Category.assoc, localizedRefinedModelFullIso_hom_snd]
    change targetLiftOfEqMap r0 t v rfl ≫ pullback.snd (G.baseChange b).hom v =
      targetLiftOfEqMap r t w hd ≫ pullback.snd G.hom w
    exact hnS.trans hdS.symm

 theorem targetLift_associator_inv_readback
    {S C E K : Scheme} (A : CommGroupSchemeOver S) (G : CommGroupSchemeOver C)
    (d : S ⟶ C) (q : A.carrier ⟶ G.carrier) (r : Readback A G d q)
    (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w)
    (t : S ⟶ K) (hd : d = t ≫ w) :
    let h0 : d = (t ≫ v) ≫ b := by rw [Category.assoc,h]; exact hd
    targetLiftOfEqMap r t w hd ≫
      (localizedRefinedModelFullIso G.hom b v w h).inv =
    targetLiftOfEqMap (targetLiftOfEq r (t ≫ v) b h0) t v rfl := by
  dsimp only
  rw [← targetLift_associator_readback A G d q r b v w h t hd,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end VasiuICM.TwoPatchGroupReflection.Readback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.targetLift_associator_readback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.targetLift_associator_inv_readback
