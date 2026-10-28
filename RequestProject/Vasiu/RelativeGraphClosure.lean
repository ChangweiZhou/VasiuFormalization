import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The actual schematic graph closure of one original chart map.
The projection is proper OVER X when the projective/proper factor is proper
over S. This alone does not assert properness over S, surjectivity, or any
global quasiprojectivity statement. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X P S : Scheme.{u}} (p : X ⟶ S) (q : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : a ≫ q = U.ι ≫ p)

def relativeChartGraph : U.toScheme ⟶ pullback p q :=
  pullback.lift U.ι a ha.symm

abbrev relativeGraphClosure : Scheme.{u} := (relativeChartGraph p q U a ha).image

def relativeGraphClosureProjection : relativeGraphClosure p q U a ha ⟶ X :=
  (relativeChartGraph p q U a ha).imageι ≫ pullback.fst p q

def relativeGraphClosureToProperFactor : relativeGraphClosure p q U a ha ⟶ P :=
  (relativeChartGraph p q U a ha).imageι ≫ pullback.snd p q

def relativeChartToGraphClosure : U.toScheme ⟶ relativeGraphClosure p q U a ha :=
  (relativeChartGraph p q U a ha).toImage

@[reassoc]
theorem relativeChartToGraphClosure_projection :
    relativeChartToGraphClosure p q U a ha ≫ relativeGraphClosureProjection p q U a ha = U.ι := by
  simp [relativeChartToGraphClosure,relativeGraphClosureProjection,relativeChartGraph]

@[reassoc]
theorem relativeChartToGraphClosure_factor :
    relativeChartToGraphClosure p q U a ha ≫ relativeGraphClosureToProperFactor p q U a ha = a := by
  simp [relativeChartToGraphClosure,relativeGraphClosureToProperFactor,relativeChartGraph]

theorem relativeGraphClosure_over :
    relativeGraphClosureProjection p q U a ha ≫ p =
      relativeGraphClosureToProperFactor p q U a ha ≫ q := by
  simp only [relativeGraphClosureProjection,relativeGraphClosureToProperFactor,Category.assoc]
  rw [pullback.condition]

instance relativeGraphClosureProjection_isProper [IsProper q] :
    IsProper (relativeGraphClosureProjection p q U a ha) := by
  dsimp only [relativeGraphClosureProjection]
  infer_instance

end VasiuICM
#print axioms VasiuICM.relativeChartToGraphClosure_projection
#print axioms VasiuICM.relativeChartToGraphClosure_factor
#print axioms VasiuICM.relativeGraphClosureProjection_isProper
