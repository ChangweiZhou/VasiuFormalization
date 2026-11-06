import RequestProject.Reuse.CategoricalDependentIterationLeftSuccessor
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC
variable (C : Type uC) [Category.{vC} C] (F : C ⥤ C)
def consume_dependentEndofunctorIterateLeftSuccIso (n : ℕ) :
  (dependentEndofunctorIterate C F (n+1)) ≅ F ⋙ (dependentEndofunctorIterate C F n) := dependentEndofunctorIterateLeftSuccIso C F n

def consume_dependentNatTransIterate_one_app (η : 𝟭 C ⟶ F) (X : C) :
  (dependentNatTransIterate C F η 1).app X = η.app X := dependentNatTransIterate_one_app C F η X

def consume_dependentNatTransIterate_index_transport (η : 𝟭 C ⟶ F) (j l : ℕ) (h : j = l) (X : C) :
  (dependentNatTransIterate C F η j).app X ≫ eqToHom (Functor.congr_obj (congrArg (dependentEndofunctorIterate C F) h) X) = (dependentNatTransIterate C F η l).app X := dependentNatTransIterate_index_transport C F η j l h X

def consume_dependentNatTransIterate_leftSucc_app (η : 𝟭 C ⟶ F) (n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (n+1)).app X ≫ (dependentEndofunctorIterateLeftSuccIso C F n).hom.app X =
    (dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map (η.app X) := dependentNatTransIterate_leftSucc_app C F η n X

example (n : ℕ) : dependentEndofunctorIterateLeftSuccIso C F n =
  (eqToIso (congrArg (dependentEndofunctorIterate C F) (Nat.add_comm n 1))) ≪≫
    (dependentEndofunctorIterateAddIso C F 1 n) ≪≫
      (Functor.isoWhiskerRight (Functor.leftUnitor F) (dependentEndofunctorIterate C F n)) := rfl
example (n : ℕ) : (dependentEndofunctorIterate C F (n+1)) ≅ F ⋙ (dependentEndofunctorIterate C F n) := by
  let e := dependentEndofunctorIterateLeftSuccIso C F n
  exact { hom := { app := e.hom.app, naturality := e.hom.naturality },
           inv := { app := e.inv.app, naturality := e.inv.naturality },
           hom_inv_id := e.hom_inv_id,
           inv_hom_id := e.inv_hom_id }
example (n : ℕ) (X : C) :
  (dependentEndofunctorIterateLeftSuccIso C F n).hom.app X =
    (eqToHom (congrArg (dependentEndofunctorIterate C F) (Nat.add_comm n 1))).app X ≫
      (dependentEndofunctorIterateAddIso C F 1 n).hom.app X ≫
        (dependentEndofunctorIterate C F n).map ((Functor.leftUnitor F).hom.app X) := by
  simp only [dependentEndofunctorIterateLeftSuccIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
example (n : ℕ) (X : C) :
  (dependentEndofunctorIterateLeftSuccIso C F n).inv.app X =
    (dependentEndofunctorIterate C F n).map ((Functor.leftUnitor F).inv.app X) ≫
      (dependentEndofunctorIterateAddIso C F 1 n).inv.app X ≫
        (eqToHom (congrArg (dependentEndofunctorIterate C F) (Nat.add_comm n 1)).symm).app X := by
  simp only [dependentEndofunctorIterateLeftSuccIso, Iso.trans_inv, NatTrans.comp_app,
    eqToIso.inv, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Category.assoc]
end VasiuICM
