import RequestProject.Vasiu.PointedCarrierIsoBaseChange

/-! The actual noetherian-model local family and the direct original local
family are pointed-isomorphic along a literal neighborhood factorization. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem exists_pointed_model_neighborhood_comparison
    {S T U W : Scheme.{u}} (A0 : AbelianSchemeCore S)
    (A : AbelianSchemeCore T) (q : T ⟶ S)
    (e : (A0.baseChange q).carrier ≅ A.carrier)
    (he : e.hom ≫ A.hom = (A0.baseChange q).hom)
    (hpoint : (A0.baseChange q).one ≫ e.hom = A.one)
    (i : U ⟶ S) (j : W ⟶ T) (k : W ⟶ U) (hk : k ≫ i = j ≫ q) :
    ∃ E : ((A0.baseChange i).baseChange k).carrier ≅ (A.baseChange j).carrier,
      E.hom ≫ (A.baseChange j).hom = ((A0.baseChange i).baseChange k).hom ∧
      ((A0.baseChange i).baseChange k).one ≫ E.hom = (A.baseChange j).one := by
  obtain ⟨C,hC,hCpoint⟩ := A0.exists_pointed_baseChange_congr_iso hk
  let D := (A0.baseChange q).pointedCarrierIsoBaseChange A e he j
  let E := A0.iteratedBaseChangeCarrierIso i k ≪≫ C ≪≫
    (A0.iteratedBaseChangeCarrierIso q j).symm ≪≫ D
  refine ⟨E,?_,?_⟩
  · dsimp only [E,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc,Category.assoc,Category.assoc]
    rw [pointedCarrierIsoBaseChange_hom_hom,
      A0.iteratedBaseChangeCarrierIso_inv_hom,hC,
      A0.iteratedBaseChangeCarrierIso_hom_hom]
  · dsimp only [E,Iso.trans_hom,Iso.symm_hom]
    rw [← Category.assoc,← Category.assoc,← Category.assoc,
      A0.iteratedBaseChangeCarrierIso_one_hom,hCpoint,
      A0.iteratedBaseChangeCarrierIso_one_inv]
    exact (A0.baseChange q).pointedCarrierIsoBaseChange_one_hom A e he hpoint j

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_pointed_model_neighborhood_comparison
