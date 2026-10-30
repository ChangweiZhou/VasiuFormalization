import RequestProject.Vasiu.IntegralLevelThreeSpecialFibreCoordinates
import RequestProject.Vasiu.StandardModularLevelThreeCoordinatePoints

/-! An actual scalar-preserving evaluation of the ORIGINAL localized coordinate
ring above every algebraically closed base specialization with 3 nonzero.
No nonempty-fibre or faithfully-flat hypothesis is supplied. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]

def specialFibreCoordinatePoint (h3 : (3 : K) ≠ 0) : CoordinatePoint K where
  b := Classical.choose (exists_specialFibre_coordinate_root (K := K))
  c := -(3 : K)⁻¹
  relation := specialFibre_coordinate_relation h3 _
    (Classical.choose_spec (exists_specialFibre_coordinate_root (K := K)))
  denominator_isUnit := by
    rw [specialFibre_coordinate_denominator h3]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero h3))

def specialFibreCoordinateEvaluation (h3 : (3 : K) ≠ 0) : CoordinateRing R →ₐ[R] K :=
  coordinatePointEval R (specialFibreCoordinatePoint K h3)

theorem specialFibreCoordinateEvaluation_scalar (h3 : (3 : K) ≠ 0) (r : R) :
    specialFibreCoordinateEvaluation R K h3 (algebraMap R (CoordinateRing R) r) =
      algebraMap R K r :=
  (specialFibreCoordinateEvaluation R K h3).commutes r

theorem coordinate_natCast_unit_geometric_ne_zero (h3 : (3 : K) ≠ 0)
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) : (n : K) ≠ 0 := by
  have hu := hn.map (specialFibreCoordinateEvaluation R K h3).toMonoidHom
  have hne := hu.ne_zero
  intro hz
  exact hne ((map_natCast (specialFibreCoordinateEvaluation R K h3).toRingHom n).trans hz)

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.specialFibreCoordinatePoint
#print axioms VasiuICM.StandardModularIntegralLevelThree.specialFibreCoordinateEvaluation_scalar
#print axioms VasiuICM.StandardModularIntegralLevelThree.coordinate_natCast_unit_geometric_ne_zero
