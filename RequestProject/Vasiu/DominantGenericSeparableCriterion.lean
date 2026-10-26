import RequestProject.Vasiu.DominantFunctionFieldMap
import RequestProject.Vasiu.LocalParameterGenericSeparable
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! The local criterion for the SAME actual geometric generic-field map.
Local maximal-ideal and residue hypotheses remain explicit here; final
original-curve attachment must produce them. No alternate field action. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace VasiuICM
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g] [LocallyOfFiniteType g]

theorem dominantFunctionFieldMap_isSeparable_of_stalk
    (x : X) :
    letI : Algebra (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
      (g.stalkMap x).hom.toAlgebra
    letI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
    Algebra.IsSeparable (ResidueField (Y.presheaf.stalk (g x)))
        (ResidueField (X.presheaf.stalk x)) →
    (maximalIdeal (Y.presheaf.stalk (g x))).map (g.stalkMap x).hom =
        maximalIdeal (X.presheaf.stalk x) →
    letI : Algebra Y.functionField X.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    Algebra.IsSeparable Y.functionField X.functionField := by
  letI : Algebra (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    (g.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  intro hres hmax
  letI := hres
  letI : Algebra Y.functionField X.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  letI : Algebra (Y.presheaf.stalk (g x)) X.functionField :=
    ((algebraMap (X.presheaf.stalk x) X.functionField).comp (g.stalkMap x).hom).toAlgebra
  letI : IsScalarTower (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) X.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower (Y.presheaf.stalk (g x)) Y.functionField X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    exact (CommRingCat.hom_ext_iff.mp (dominantFunctionFieldMap_stalk_square g x)).symm
  letI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  letI : Algebra.EssFiniteType (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap g x
  exact fractionField_isSeparable_of_local_parameter
    (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)
    Y.functionField X.functionField hmax

end VasiuICM


#print axioms VasiuICM.dominantFunctionFieldMap_isSeparable_of_stalk
