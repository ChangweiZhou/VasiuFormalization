import RequestProject.Vasiu.IntegralThreeTorsionEquations
import RequestProject.Vasiu.IntegralThreeTorsionCoordinateUnits
import RequestProject.Vasiu.IntegralThreeTorsionFactorization
import RequestProject.Vasiu.ThreeTorsionSplitAlgebra

/-! Literal split torsion data over the original integral coefficient ring.
This packages polynomial coordinates and actual unit differences; it does not
identify a manufactured quotient with the intrinsic multiplication kernel. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
variable (R : Type) [CommRing R]

def universalTorsionData : ThreeTorsionSplitAlgebra.TorsionData (CoordinateRing R) where
  a1 := a1Coord R
  a3 := a3Coord R
  xs := xCoordinates R
  ys := yCoordinates R
  three_isUnit := coordinateThree_isUnit R
  xs_sub_isUnit h := xc_sub_isUnit R h
  ys_sub_isUnit := yc_sub_isUnit R
  equation := sectionEquation R
  ys_sum := yc_add_yc R

@[simp] theorem universalTorsionData_xs (k : Fin 4) :
    (universalTorsionData R).xs k = xCoordinates R k := rfl
@[simp] theorem universalTorsionData_ys (k : Fin 4) (s : Bool) :
    (universalTorsionData R).ys k s = yCoordinates R k s := rfl

theorem universalTorsionData_firstPoint :
    (universalTorsionData R).xs 0 = 0 ∧ (universalTorsionData R).ys 0 false = 0 :=
  ⟨rfl,rfl⟩

theorem universalTorsionData_secondPoint :
    (universalTorsionData R).xs 1 = cCoord R ∧
    (universalTorsionData R).ys 1 false = bCoord R + cCoord R := by
  refine ⟨rfl,?_⟩
  change cCoord R + cCoord R * tParameter R = bCoord R + cCoord R
  rw [c_mul_tParam,add_comm]

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.universalTorsionData
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.universalTorsionData_firstPoint
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.universalTorsionData_secondPoint
