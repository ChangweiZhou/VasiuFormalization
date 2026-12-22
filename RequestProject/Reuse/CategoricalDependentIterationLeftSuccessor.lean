import RequestProject.Reuse.CategoricalDependentIterationAddition
import Mathlib.CategoryTheory.EqToHom
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC
variable (C : Type uC) [Category.{vC} C] (F : C ⥤ C)
def dependentEndofunctorIterateLeftSuccIso (n : ℕ) :
  (dependentEndofunctorIterate C F (n+1)) ≅ F ⋙ (dependentEndofunctorIterate C F n) :=   (eqToIso (congrArg (dependentEndofunctorIterate C F) (Nat.add_comm n 1))) ≪≫
    (dependentEndofunctorIterateAddIso C F 1 n) ≪≫
      (Functor.isoWhiskerRight (Functor.leftUnitor F) (dependentEndofunctorIterate C F n))

theorem dependentNatTransIterate_one_app (η : 𝟭 C ⟶ F) (X : C) :
  (dependentNatTransIterate C F η 1).app X = η.app X := by
  change (𝟙 X) ≫ η.app X = η.app X
  exact Category.id_comp _

theorem dependentNatTransIterate_index_transport (η : 𝟭 C ⟶ F) (j l : ℕ) (h : j = l) (X : C) :
  (dependentNatTransIterate C F η j).app X ≫ eqToHom (Functor.congr_obj (congrArg (dependentEndofunctorIterate C F) h) X) = (dependentNatTransIterate C F η l).app X := by
  subst l
  simp only [eqToHom_refl, Category.comp_id]

theorem dependentNatTransIterate_leftSucc_app (η : 𝟭 C ⟶ F) (n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (n+1)).app X ≫ (dependentEndofunctorIterateLeftSuccIso C F n).hom.app X =
    (dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map (η.app X) := by
  simp only [dependentEndofunctorIterateLeftSuccIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app]
  rw [← Category.assoc, dependentNatTransIterate_index_transport C F η (n+1) (1+n) (Nat.add_comm n 1) X]
  rw [(dependentEndofunctorIterate C F n).map_id (F.obj X)]
  rw [← Category.assoc]
  refine (Category.comp_id _).trans ?_
  simpa only [dependentNatTransIterate_one_app] using!
    (dependentNatTransIterate_add_app_alt C F η 1 n X)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.dependentEndofunctorIterateLeftSuccIso
#print axioms VasiuICM.dependentEndofunctorIterateLeftSuccIso
#check @VasiuICM.dependentNatTransIterate_one_app
#print axioms VasiuICM.dependentNatTransIterate_one_app
#check @VasiuICM.dependentNatTransIterate_index_transport
#print axioms VasiuICM.dependentNatTransIterate_index_transport
#check @VasiuICM.dependentNatTransIterate_leftSucc_app
#print axioms VasiuICM.dependentNatTransIterate_leftSucc_app
