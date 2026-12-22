import RequestProject.Reuse.GroupReadbackTargetLiftCartesian
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection

 def overlapBaseChangeIso {T T' : Scheme.{u}} (G H : CommGroupSchemeOver T)
    (e : G.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = G.hom) (c : T' ⟶ T) :
    (G.baseChange c).carrier ≅ (H.baseChange c).carrier where
  hom := pullback.map G.hom c H.hom c e.hom (𝟙 T') (𝟙 T)
    (by simpa using! he.symm) (by simp)
  inv := pullback.map H.hom c G.hom c e.inv (𝟙 T') (𝟙 T)
    (by simpa only [Category.comp_id] using!
      (show e.inv ≫ G.hom = H.hom by rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]).symm)
    (by simp)
  hom_inv_id := by
    apply pullback.hom_ext <;> simp [pullback.map, Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp [pullback.map, Category.assoc]

@[reassoc] theorem overlapBaseChangeIso_hom_fst {T T' : Scheme.{u}}
    (G H : CommGroupSchemeOver T) (e : G.carrier ≅ H.carrier)
    (he : e.hom ≫ H.hom = G.hom) (c : T' ⟶ T) :
    (overlapBaseChangeIso G H e he c).hom ≫ pullback.fst H.hom c =
      pullback.fst G.hom c ≫ e.hom := by
  simp [overlapBaseChangeIso, pullback.map]

@[reassoc] theorem overlapBaseChangeIso_hom_snd {T T' : Scheme.{u}}
    (G H : CommGroupSchemeOver T) (e : G.carrier ≅ H.carrier)
    (he : e.hom ≫ H.hom = G.hom) (c : T' ⟶ T) :
    (overlapBaseChangeIso G H e he c).hom ≫ pullback.snd H.hom c =
      pullback.snd G.hom c := by
  simp [overlapBaseChangeIso, pullback.map]

 theorem targetLift_overlap_readback {S T T' : Scheme.{u}}
    (A : CommGroupSchemeOver S) (G H : CommGroupSchemeOver T)
    (b : S ⟶ T) (qG : A.carrier ⟶ G.carrier) (qH : A.carrier ⟶ H.carrier)
    (rG : Readback A G b qG) (rH : Readback A H b qH)
    (e : G.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = G.hom)
    (hq : qG ≫ e.hom = qH) (b' : S ⟶ T') (c : T' ⟶ T) (hb : b = b' ≫ c) :
    Readback.targetLiftOfEqMap rG b' c hb ≫ (overlapBaseChangeIso G H e he c).hom =
      Readback.targetLiftOfEqMap rH b' c hb := by
  apply pullback.hom_ext
  · rw [Category.assoc, overlapBaseChangeIso_hom_fst, ← Category.assoc,
      Readback.targetLiftOfEqMap_fst, hq, Readback.targetLiftOfEqMap_fst]
  · rw [Category.assoc, overlapBaseChangeIso_hom_snd,
      Readback.targetLiftOfEqMap_snd, Readback.targetLiftOfEqMap_snd]

 theorem targetLift_overlap_inv_readback {S T T' : Scheme.{u}}
    (A : CommGroupSchemeOver S) (G H : CommGroupSchemeOver T)
    (b : S ⟶ T) (qG : A.carrier ⟶ G.carrier) (qH : A.carrier ⟶ H.carrier)
    (rG : Readback A G b qG) (rH : Readback A H b qH)
    (e : G.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = G.hom)
    (hq : qG ≫ e.hom = qH) (b' : S ⟶ T') (c : T' ⟶ T) (hb : b = b' ≫ c) :
    Readback.targetLiftOfEqMap rH b' c hb ≫ (overlapBaseChangeIso G H e he c).inv =
      Readback.targetLiftOfEqMap rG b' c hb := by
  rw [← targetLift_overlap_readback A G H b qG qH rG rH e he hq b' c hb,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end VasiuICM.TwoPatchGroupReflection
#print axioms VasiuICM.TwoPatchGroupReflection.overlapBaseChangeIso
#print axioms VasiuICM.TwoPatchGroupReflection.targetLift_overlap_readback
#print axioms VasiuICM.TwoPatchGroupReflection.targetLift_overlap_inv_readback
