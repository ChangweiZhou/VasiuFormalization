import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Opaque equality receiver with a literal coefficient ring map. The scalar
structure is created from that exact map only inside the proof. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
namespace OriginalPrescribedDrinfeldAlgebra
variable {R : Type} [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem points_ext_of_coefficientMap {T : Type} [CommRing T]
    (c : CoordinateRing R →+* T)
    (f g : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D.carrier))
    (hf : f ≫ D.baseMap = Spec.map (CommRingCat.ofHom c))
    (hg : g ≫ D.baseMap = Spec.map (CommRingCat.ofHom c))
    (hP : f ≫ D.first.val = g ≫ D.first.val)
    (hQ : f ≫ D.second.val = g ≫ D.second.val) : f=g := by
  letI : Algebra (CoordinateRing R) T := c.toAlgebra
  exact D.points_ext f g hf hg hP hQ

end OriginalPrescribedDrinfeldAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.points_ext_of_coefficientMap
