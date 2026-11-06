import RequestProject.Reuse.CategoricalDependentIterationLeftSuccessor
import Mathlib.CategoryTheory.Whiskering
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC uD vD uE vE
variable (C : Type uC) [Category.{vC} C]
  (D : Type uD) [Category.{vD} D]
  (E : Type uE) [Category.{vE} E]
  (F : C ⥤ C) (T : D ⥤ D) (H : C ⥤ (D ⥤ E))
  (θ : H ⋙ (Functor.whiskeringLeft D D E).obj T ≅ F ⋙ H)
def dependentThetaIterateIso : (n : ℕ) → (X : C) →
    ((dependentEndofunctorIterate D T n) ⋙ H.obj X) ≅ H.obj ((dependentEndofunctorIterate C F n).obj X)
  | 0, X => Functor.leftUnitor (H.obj X)
  | n + 1, X => (Functor.isoWhiskerRight (dependentEndofunctorIterateLeftSuccIso D T n) (H.obj X)) ≪≫
      (Functor.associator T (dependentEndofunctorIterate D T n) (H.obj X)) ≪≫
        (Functor.isoWhiskerLeft T (dependentThetaIterateIso n X)) ≪≫
          (θ.app ((dependentEndofunctorIterate C F n).obj X))

theorem dependentThetaIterateIso_zero (X : C) :
  dependentThetaIterateIso C D E F T H θ 0 X = Functor.leftUnitor (H.obj X) := rfl

theorem dependentThetaIterateIso_succ (n : ℕ) (X : C) :
  dependentThetaIterateIso C D E F T H θ (n+1) X = (Functor.isoWhiskerRight (dependentEndofunctorIterateLeftSuccIso D T n) (H.obj X)) ≪≫
      (Functor.associator T (dependentEndofunctorIterate D T n) (H.obj X)) ≪≫
        (Functor.isoWhiskerLeft T (dependentThetaIterateIso C D E F T H θ n X)) ≪≫
          (θ.app ((dependentEndofunctorIterate C F n).obj X)) := rfl

theorem dependentThetaIterateIso_natural (n : ℕ) (X Y : C) (f : X ⟶ Y) :
  Functor.whiskerLeft (dependentEndofunctorIterate D T n) (H.map f) ≫ (dependentThetaIterateIso C D E F T H θ n Y).hom =
    (dependentThetaIterateIso C D E F T H θ n X).hom ≫ H.map ((dependentEndofunctorIterate C F n).map f) := by
  induction n with
  | zero =>
    apply NatTrans.ext
    funext Z
    change (H.map f).app Z ≫ 𝟙 ((H.obj Y).obj Z) =
      𝟙 ((H.obj X).obj Z) ≫ (H.map f).app Z
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih =>
    apply NatTrans.ext
    funext Z
    have hleft := (H.map f).naturality
      ((dependentEndofunctorIterateLeftSuccIso D T n).hom.app Z)
    have hind := congrArg (fun α => α.app (T.obj Z)) ih
    have htheta := congrArg (fun α => α.app Z)
      (θ.hom.naturality ((dependentEndofunctorIterate C F n).map f))
    simp only [dependentThetaIterateIso_succ, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.id_comp] at ⊢
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hind
    simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map,
      Functor.whiskerLeft_app, NatTrans.comp_app] at htheta
    change (H.map f).app ((dependentEndofunctorIterate D T (n+1)).obj Z) ≫
      ((H.obj Y).map ((dependentEndofunctorIterateLeftSuccIso D T n).hom.app Z) ≫
        ((dependentThetaIterateIso C D E F T H θ n Y).hom.app (T.obj Z) ≫
          (θ.hom.app ((dependentEndofunctorIterate C F n).obj Y)).app Z)) =
      ((H.obj X).map ((dependentEndofunctorIterateLeftSuccIso D T n).hom.app Z) ≫
        ((dependentThetaIterateIso C D E F T H θ n X).hom.app (T.obj Z) ≫
          (θ.hom.app ((dependentEndofunctorIterate C F n).obj X)).app Z)) ≫
        (H.map (F.map ((dependentEndofunctorIterate C F n).map f))).app Z
    have hl' := congrArg (fun q => q ≫
      (dependentThetaIterateIso C D E F T H θ n Y).hom.app (T.obj Z) ≫
      (θ.hom.app ((dependentEndofunctorIterate C F n).obj Y)).app Z) hleft.symm
    have hi' := congrArg (fun q =>
      (H.obj X).map ((dependentEndofunctorIterateLeftSuccIso D T n).hom.app Z) ≫ q ≫
      (θ.hom.app ((dependentEndofunctorIterate C F n).obj Y)).app Z) hind
    have ht' := congrArg (fun q =>
      (H.obj X).map ((dependentEndofunctorIterateLeftSuccIso D T n).hom.app Z) ≫
      (dependentThetaIterateIso C D E F T H θ n X).hom.app (T.obj Z) ≫ q) htheta
    simp only [Category.assoc] at hl' hi' ht' ⊢
    exact hl'.trans (hi'.trans ht')
end VasiuICM
set_option pp.universes true
#check @VasiuICM.dependentThetaIterateIso
#print axioms VasiuICM.dependentThetaIterateIso
#check @VasiuICM.dependentThetaIterateIso_zero
#print axioms VasiuICM.dependentThetaIterateIso_zero
#check @VasiuICM.dependentThetaIterateIso_succ
#print axioms VasiuICM.dependentThetaIterateIso_succ
#check @VasiuICM.dependentThetaIterateIso_natural
#print axioms VasiuICM.dependentThetaIterateIso_natural
