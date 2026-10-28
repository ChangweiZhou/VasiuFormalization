import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.CategoryTheory.Filtered.Basic

/-! The ACTUAL finite coefficient subalgebras over a fixed coefficient ring.
Each stage contains its structural image, and maps are literal inclusions. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable (D R : Type u) [CommRing D] [CommRing R] [Algebra D R]

abbrev FiniteCoefficientIndex := {E : Subalgebra D R // E.FG}

instance finiteCoefficientIndex_nonempty : Nonempty (FiniteCoefficientIndex D R) :=
  ⟨⟨⊥,Subalgebra.fg_bot⟩⟩

instance finiteCoefficientIndex_directed : IsDirectedOrder (FiniteCoefficientIndex D R) where
  directed E F := by
    refine ⟨⟨E.1 ⊔ F.1,E.2.sup F.2⟩,?_,?_⟩
    · change E.1 ≤ E.1 ⊔ F.1
      exact le_sup_left
    · change F.1 ≤ E.1 ⊔ F.1
      exact le_sup_right

def finiteCoefficientRingDiagram : FiniteCoefficientIndex D R ⥤ CommRingCat.{u} where
  obj E := CommRingCat.of E.1
  map {E F} h := CommRingCat.ofHom (Subalgebra.inclusion (leOfHom h)).toRingHom
  map_id E := by ext x; rfl
  map_comp f g := by ext x; rfl

def finiteCoefficientRingCocone : Cocone (finiteCoefficientRingDiagram D R) where
  pt := CommRingCat.of R
  ι :=
    { app := fun E => CommRingCat.ofHom E.1.val.toRingHom
      naturality := fun E F h => by ext x; rfl }

instance finiteCoefficientIndex_noetherian [IsNoetherianRing D]
    (E : FiniteCoefficientIndex D R) : IsNoetherianRing E.1 :=
  isNoetherianRing_of_fg E.2

end VasiuICM
#print axioms VasiuICM.finiteCoefficientRingDiagram
#print axioms VasiuICM.finiteCoefficientRingCocone
