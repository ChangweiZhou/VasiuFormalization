import RequestProject.Vasiu.RelativeGraphClosure

/-! A graph closure over a DENSE actual open has a proper surjective
projection to the original scheme. No quasiprojectivity or properness over
the base is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X P S : Scheme.{u}} (p : X ⟶ S) (q : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : a ≫ q = U.ι ≫ p)
  [IsProper q]

theorem relativeGraphClosureProjection_surjective [IsDominant U.ι] :
    Surjective (relativeGraphClosureProjection p q U a ha) := by
  haveI : IsDominant (relativeChartToGraphClosure p q U a ha ≫
      relativeGraphClosureProjection p q U a ha) := by
    rw [relativeChartToGraphClosure_projection]
    infer_instance
  letI : IsDominant (relativeGraphClosureProjection p q U a ha) :=
    IsDominant.of_comp (relativeChartToGraphClosure p q U a ha)
      (relativeGraphClosureProjection p q U a ha)
  infer_instance

end VasiuICM
#print axioms VasiuICM.relativeGraphClosureProjection_surjective
