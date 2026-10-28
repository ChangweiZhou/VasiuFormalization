--  IsIso cancellation for exact canonical pasting.
import RequestProject.Vasiu.CanonicalBaseChangePasting

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S Y T Z B : Scheme.{u}}
  (p : X ⟶ S) (q : Y ⟶ T) (f : Y ⟶ X) (g : T ⟶ S)
  (r : Z ⟶ B) (a : Z ⟶ Y) (b : B ⟶ T)
  (h1 : f ≫ p = q ≫ g) (h2 : a ≫ q = r ≫ b)

/-- Source localization use: when the first square's canonical map is an
isomorphism (in particular an actual open square), the outer canonical map is
an isomorphism exactly when the second square's canonical map is. -/
theorem canonicalBaseChange_pasting_isIso_iff_second (M : X.Modules)
    [IsIso (pushforwardBaseChangeHom p q f g h1 M)] :
    IsIso (pushforwardBaseChangeHom p r (a ≫ f) (b ≫ g)
      (baseChangePastingSquare p q f g r a b h1 h2) M) ↔
    IsIso (pushforwardBaseChangeHom q r a b h2
      ((Scheme.Modules.pullback f).obj M)) := by
  rw [pushforwardBaseChangeHom_pasting p q f g r a b h1 h2 M]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]

/-- Target localization use: an invertible second square identifies the
outer IsIso property with that of the actual pullback of the first map. -/
theorem canonicalBaseChange_pasting_isIso_iff_pullback_first (M : X.Modules)
    [IsIso (pushforwardBaseChangeHom q r a b h2
      ((Scheme.Modules.pullback f).obj M))] :
    IsIso (pushforwardBaseChangeHom p r (a ≫ f) (b ≫ g)
      (baseChangePastingSquare p q f g r a b h1 h2) M) ↔
    IsIso ((Scheme.Modules.pullback b).map
      (pushforwardBaseChangeHom p q f g h1 M)) := by
  rw [pushforwardBaseChangeHom_pasting p q f g r a b h1 h2 M]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]

end VasiuICM
#print axioms VasiuICM.canonicalBaseChange_pasting_isIso_iff_second
