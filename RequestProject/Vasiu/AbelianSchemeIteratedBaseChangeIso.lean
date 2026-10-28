import RequestProject.Vasiu.AbelianSchemeBaseChange
import RequestProject.Vasiu.IteratedTargetPullbackIso

/-! The actual iterated and direct original base-changed carrier schemes are
canonically isomorphic over their common base, preserving the original identity
section. This is an isomorphism of schemes, not an equality of carriers. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S T W : Scheme.{u}} (A : AbelianSchemeCore S)
  (g : T ⟶ S) (j : W ⟶ T)

def iteratedBaseChangeCarrierIso :
    ((A.baseChange g).baseChange j).carrier ≅ (A.baseChange (j ≫ g)).carrier :=
  iteratedTargetPullbackIso A.hom g j

@[reassoc (attr := simp)]
theorem iteratedBaseChangeCarrierIso_hom_hom :
    (A.iteratedBaseChangeCarrierIso g j).hom ≫ (A.baseChange (j ≫ g)).hom =
      ((A.baseChange g).baseChange j).hom :=
  iteratedTargetPullbackIso_hom_snd A.hom g j

@[reassoc (attr := simp)]
theorem iteratedBaseChangeCarrierIso_one_hom :
    ((A.baseChange g).baseChange j).one ≫
      (A.iteratedBaseChangeCarrierIso g j).hom = (A.baseChange (j ≫ g)).one := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    change ((A.baseChange g).baseChange j).one ≫
        (iteratedTargetPullbackIso A.hom g j).hom ≫ pullback.fst A.hom (j ≫ g) =
      (A.baseChange (j ≫ g)).one ≫ pullback.fst A.hom (j ≫ g)
    rw [iteratedTargetPullbackIso_hom_fst]
    rw [← Category.assoc]
    change (((A.baseChange g).baseChange j).one ≫
      pullback.fst (A.baseChange g).hom j) ≫ pullback.fst A.hom g =
      (A.baseChange (j ≫ g)).one ≫ pullback.fst A.hom (j ≫ g)
    rw [(A.baseChange g).baseChange_one_comp_fst j]
    rw [Category.assoc, A.baseChange_one_comp_fst g,
      A.baseChange_one_comp_fst (j ≫ g), Category.assoc]
  · simp only [Category.assoc]
    change ((A.baseChange g).baseChange j).one ≫
        (iteratedTargetPullbackIso A.hom g j).hom ≫ pullback.snd A.hom (j ≫ g) =
      (A.baseChange (j ≫ g)).one ≫ pullback.snd A.hom (j ≫ g)
    rw [iteratedTargetPullbackIso_hom_snd]
    change ((A.baseChange g).baseChange j).one ≫
      pullback.snd (A.baseChange g).hom j =
      (A.baseChange (j ≫ g)).one ≫ pullback.snd A.hom (j ≫ g)
    rw [(A.baseChange g).baseChange_one_comp_snd j,
      A.baseChange_one_comp_snd (j ≫ g)]

@[reassoc (attr := simp)]
theorem iteratedBaseChangeCarrierIso_inv_hom :
    (A.iteratedBaseChangeCarrierIso g j).inv ≫ ((A.baseChange g).baseChange j).hom =
      (A.baseChange (j ≫ g)).hom := by
  rw [← A.iteratedBaseChangeCarrierIso_hom_hom g j]
  simp

@[reassoc (attr := simp)]
theorem iteratedBaseChangeCarrierIso_one_inv :
    (A.baseChange (j ≫ g)).one ≫ (A.iteratedBaseChangeCarrierIso g j).inv =
      ((A.baseChange g).baseChange j).one := by
  apply (cancel_mono (A.iteratedBaseChangeCarrierIso g j).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    A.iteratedBaseChangeCarrierIso_one_hom g j]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.iteratedBaseChangeCarrierIso_one_hom
#print axioms VasiuICM.AbelianSchemeCore.iteratedBaseChangeCarrierIso_one_inv
