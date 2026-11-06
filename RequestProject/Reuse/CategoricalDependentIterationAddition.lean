import RequestProject.Reuse.CategoricalDependentIteration
import Mathlib.CategoryTheory.Whiskering
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC
variable (C : Type uC) [Category.{vC} C] (F : C ⥤ C)
def dependentEndofunctorIterateAddIso (m : ℕ) : (n : ℕ) → (dependentEndofunctorIterate C F (m+n)) ≅ (dependentEndofunctorIterate C F m) ⋙ (dependentEndofunctorIterate C F n)
  | 0 => (Functor.rightUnitor (dependentEndofunctorIterate C F m)).symm
  | n + 1 => (Functor.isoWhiskerRight (dependentEndofunctorIterateAddIso m n) F) ≪≫
      Functor.associator (dependentEndofunctorIterate C F m) (dependentEndofunctorIterate C F n) F

theorem dependentEndofunctorIterateAddIso_zero_hom_app (m : ℕ) (X : C) :
  (dependentEndofunctorIterateAddIso C F m 0).hom.app X = 𝟙 ((dependentEndofunctorIterate C F m).obj X) := by
  rfl

theorem dependentEndofunctorIterateAddIso_succ_hom_app (m n : ℕ) (X : C) :
  (dependentEndofunctorIterateAddIso C F m (n+1)).hom.app X = F.map ((dependentEndofunctorIterateAddIso C F m n).hom.app X) := by
  change F.map ((dependentEndofunctorIterateAddIso C F m n).hom.app X) ≫ 𝟙 _ = _
  exact Category.comp_id _

theorem dependentNatTransIterate_add_app (η : 𝟭 C ⟶ F) (m n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (m+n)).app X ≫ (dependentEndofunctorIterateAddIso C F m n).hom.app X =
    (dependentNatTransIterate C F η m).app X ≫ (dependentNatTransIterate C F η n).app ((dependentEndofunctorIterate C F m).obj X) := by
  induction n with
  | zero =>
      change (dependentNatTransIterate C F η m).app X ≫ 𝟙 _ = (dependentNatTransIterate C F η m).app X ≫ 𝟙 _
      rfl
  | succ n ih =>
      rw [dependentEndofunctorIterateAddIso_succ_hom_app]
      change ((dependentNatTransIterate C F η (m+n)).app X ≫ η.app ((dependentEndofunctorIterate C F (m+n)).obj X)) ≫
        F.map ((dependentEndofunctorIterateAddIso C F m n).hom.app X) =
        (dependentNatTransIterate C F η m).app X ≫ ((dependentNatTransIterate C F η n).app ((dependentEndofunctorIterate C F m).obj X) ≫ η.app ((dependentEndofunctorIterate C F n).obj ((dependentEndofunctorIterate C F m).obj X)))
      rw [Category.assoc, ← η.naturality ((dependentEndofunctorIterateAddIso C F m n).hom.app X)]
      simp only [Functor.id_map]
      rw [← Category.assoc, ih, Category.assoc]
      rfl

theorem dependentNatTransIterate_add_app_alt (η : 𝟭 C ⟶ F) (m n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (m+n)).app X ≫ (dependentEndofunctorIterateAddIso C F m n).hom.app X =
    (dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map ((dependentNatTransIterate C F η m).app X) := by
  rw [dependentNatTransIterate_add_app]
  exact (dependentNatTransIterate C F η n).naturality ((dependentNatTransIterate C F η m).app X)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.dependentEndofunctorIterateAddIso
#print axioms VasiuICM.dependentEndofunctorIterateAddIso
#check @VasiuICM.dependentEndofunctorIterateAddIso_zero_hom_app
#print axioms VasiuICM.dependentEndofunctorIterateAddIso_zero_hom_app
#check @VasiuICM.dependentEndofunctorIterateAddIso_succ_hom_app
#print axioms VasiuICM.dependentEndofunctorIterateAddIso_succ_hom_app
#check @VasiuICM.dependentNatTransIterate_add_app
#print axioms VasiuICM.dependentNatTransIterate_add_app
#check @VasiuICM.dependentNatTransIterate_add_app_alt
#print axioms VasiuICM.dependentNatTransIterate_add_app_alt
