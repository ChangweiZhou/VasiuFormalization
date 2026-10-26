import RequestProject.Vasiu.DominantFunctionFieldMap
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Generic fields only: local quasi-finiteness gives finiteness of the
SAME dominantFunctionFieldMap algebra. No assertion that arbitrary
individual source stalks are finite over target stalks. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g]

theorem dominantFunctionFieldMap_finite [LocallyQuasiFinite g] :
    letI : Algebra Y.functionField X.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    Module.Finite Y.functionField X.functionField := by
  letI : Algebra Y.functionField X.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  let e := (Y.presheaf.stalkCongr (.of_eq (dominant_genericPoint g))).symm.commRingCatIsoToRingEquiv
  have hq : (dominantFunctionFieldMap g).hom.QuasiFinite :=
    (g.quasiFiniteAt (genericPoint X)).comp (RingHom.QuasiFinite.of_finite e.finite)
  letI : Algebra.QuasiFinite Y.functionField X.functionField := hq
  exact Module.Finite.of_quasiFinite

theorem finite_dominantFunctionFieldMap_finite [IsFinite g] :
    letI : Algebra Y.functionField X.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    Module.Finite Y.functionField X.functionField :=
  dominantFunctionFieldMap_finite g

end VasiuICM


#print axioms VasiuICM.finite_dominantFunctionFieldMap_finite
