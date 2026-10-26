import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Rebuilt adapter: base compatibility from the SAME generic map. -/
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem isDominant_fromSpecStalk_generic (X : Scheme.{u}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  constructor
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  rw [← (genericPoint_spec X).def]
  apply closure_mono
  rintro _ rfl
  exact ⟨IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X)),
    Scheme.fromSpecStalk_closedPoint⟩

theorem eq_of_generic_restriction_eq
    {X Y : Scheme.{u}} [IsIntegral X] [Y.IsSeparated]
    (f g : X ⟶ Y)
    (h : X.fromSpecStalk (genericPoint X) ≫ f =
      X.fromSpecStalk (genericPoint X) ≫ g) : f = g := by
  letI := isDominant_fromSpecStalk_generic X
  exact ext_of_isDominant (X.fromSpecStalk (genericPoint X)) h

theorem over_base_of_generic_restriction_eq
    {X Y S : Scheme.{u}} [IsIntegral X] [S.IsSeparated]
    (sX : X ⟶ S) (sY : Y ⟶ S) (η : Spec X.functionField ⟶ Y)
    (hη : η ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (g : X ⟶ Y) (hg : X.fromSpecStalk (genericPoint X) ≫ g = η) :
    g ≫ sY = sX := by
  apply eq_of_generic_restriction_eq
  rw [← Category.assoc, hg, hη]

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.eq_of_generic_restriction_eq
#print axioms VasiuICM.RationalExtension.over_base_of_generic_restriction_eq
