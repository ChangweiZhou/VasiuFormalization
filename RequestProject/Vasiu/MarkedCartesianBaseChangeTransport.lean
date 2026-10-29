import RequestProject.Vasiu.SectionGeometricFibreNonempty
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Literal base change of an existing marked Cartesian comparison. The new
base classifier is the actual composite, not a compatibility assumption. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T Y Z : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ Z)
  (F : S ⟶ Z) (f : X ⟶ Y) (g : T ⟶ S)

theorem markedCartesian_baseChange
    (H : IsPullback f p q F) :
    IsPullback (pullback.fst p g ≫ f) (pullback.snd p g) q (g ≫ F) :=
  (IsPullback.of_hasPullback p g).paste_horiz H

theorem markedCartesian_baseChange_section
    (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (t : Z ⟶ Y) (hmark : s ≫ f = F ≫ t) :
    sectionBaseChangeLift p s hs g ≫ (pullback.fst p g ≫ f) = (g ≫ F) ≫ t := by
  rw [← Category.assoc,sectionBaseChangeLift_fst,Category.assoc,hmark,Category.assoc]

end VasiuICM
#print axioms VasiuICM.markedCartesian_baseChange
#print axioms VasiuICM.markedCartesian_baseChange_section
