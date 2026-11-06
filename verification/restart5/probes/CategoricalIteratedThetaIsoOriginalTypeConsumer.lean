import RequestProject.Reuse.CategoricalIteratedThetaIso
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC uD vD uE vE
variable (C : Type uC) [Category.{vC} C]
  (D : Type uD) [Category.{vD} D]
  (E : Type uE) [Category.{vE} E]
  (F : C ⥤ C) (T : D ⥤ D) (H : C ⥤ (D ⥤ E))
  (θ : H ⋙ (Functor.whiskeringLeft D D E).obj T ≅ F ⋙ H)
def consume_iso (n : ℕ) (X : C) : ((dependentEndofunctorIterate D T n) ⋙ H.obj X) ≅ H.obj ((dependentEndofunctorIterate C F n).obj X) := (dependentThetaIterateIso C D E F T H θ n X)
example (X : C) : dependentThetaIterateIso C D E F T H θ 0 X = Functor.leftUnitor (H.obj X) := dependentThetaIterateIso_zero C D E F T H θ X
example (n : ℕ) (X : C) : dependentThetaIterateIso C D E F T H θ (n+1) X = (Functor.isoWhiskerRight (dependentEndofunctorIterateLeftSuccIso D T n) (H.obj X)) ≪≫
      (Functor.associator T (dependentEndofunctorIterate D T n) (H.obj X)) ≪≫
        (Functor.isoWhiskerLeft T (dependentThetaIterateIso C D E F T H θ n X)) ≪≫
          (θ.app ((dependentEndofunctorIterate C F n).obj X)) := dependentThetaIterateIso_succ C D E F T H θ n X
example (n : ℕ) (X : C) : let e : ((dependentEndofunctorIterate D T n) ⋙ H.obj X) ≅ H.obj ((dependentEndofunctorIterate C F n).obj X) := (dependentThetaIterateIso C D E F T H θ n X); e = ({
    hom := e.hom
    inv := e.inv
    hom_inv_id := e.hom_inv_id
    inv_hom_id := e.inv_hom_id } : ((dependentEndofunctorIterate D T n) ⋙ H.obj X) ≅ H.obj ((dependentEndofunctorIterate C F n).obj X)) := by
  intro e
  rfl
example (n : ℕ) (X : C) : (dependentThetaIterateIso C D E F T H θ n X).hom = ({
    app := (dependentThetaIterateIso C D E F T H θ n X).hom.app
    naturality := (dependentThetaIterateIso C D E F T H θ n X).hom.naturality } : _) := rfl
example (n : ℕ) (X : C) : (dependentThetaIterateIso C D E F T H θ n X).inv = ({
    app := (dependentThetaIterateIso C D E F T H θ n X).inv.app
    naturality := (dependentThetaIterateIso C D E F T H θ n X).inv.naturality } : _) := rfl
example (n : ℕ) (X Y : C) (f : X ⟶ Y) :
  Functor.whiskerLeft (dependentEndofunctorIterate D T n) (H.map f) ≫ (dependentThetaIterateIso C D E F T H θ n Y).hom =
    (dependentThetaIterateIso C D E F T H θ n X).hom ≫ H.map ((dependentEndofunctorIterate C F n).map f) := dependentThetaIterateIso_natural C D E F T H θ n X Y f
example (n : ℕ) (X : C) (Z : D) :
  (dependentThetaIterateIso C D E F T H θ n X).hom.app Z ≫ (dependentThetaIterateIso C D E F T H θ n X).inv.app Z = 𝟙 _ := by
  exact congrArg (fun α => α.app Z) (dependentThetaIterateIso C D E F T H θ n X).hom_inv_id
example (n : ℕ) (X : C) (Z : D) :
  (dependentThetaIterateIso C D E F T H θ n X).inv.app Z ≫ (dependentThetaIterateIso C D E F T H θ n X).hom.app Z = 𝟙 _ := by
  exact congrArg (fun α => α.app Z) (dependentThetaIterateIso C D E F T H θ n X).inv_hom_id
end VasiuICM
