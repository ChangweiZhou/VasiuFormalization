import RequestProject.Vasiu.FiniteCoefficientRingDiagram
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-! R is the genuine filtered colimit of its finitely generated coefficient
subalgebras. This is proved, not supplied as an inverse-limit premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable (D R : Type u) [CommRing D] [CommRing R] [Algebra D R]

def finiteCoefficientRingCoconeIsColimit :
    IsColimit (finiteCoefficientRingCocone D R) := by
  classical
  letI : ReflectsColimit (finiteCoefficientRingDiagram D R) (forget CommRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget CommRingCat.{u})
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change R at x
    let E : FiniteCoefficientIndex D R :=
      ⟨Algebra.adjoin D (↑({x} : Finset R) : Set R),Subalgebra.fg_adjoin_finset (R := D) (A := R) {x}⟩
    refine ⟨E,⟨x,Algebra.subset_adjoin (by simp)⟩,rfl⟩
  · intro E x y h
    refine ⟨E,𝟙 E,?_⟩
    change x = y
    apply Subtype.ext
    exact h

end VasiuICM
#print axioms VasiuICM.finiteCoefficientRingCoconeIsColimit
