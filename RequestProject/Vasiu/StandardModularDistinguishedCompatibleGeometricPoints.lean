import RequestProject.Vasiu.StandardModularDistinguishedCompatibleLevel
import RequestProject.Vasiu.StandardModularUniversalDrinfeldTransitionSurjective

/-! # Actual geometric upper bases reducing to the prescribed original marking -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

variable (R : Type) [CommRing R]

private theorem nonemptyFibreOfSurjective {A B : Type}
    (f : A → B) (hf : Function.Surjective f) (b : B) :
    Nonempty {a : A // f a = b} := by
  obtain ⟨a, ha⟩ := hf b
  exact ⟨⟨a, ha⟩⟩

/-- Every geometric base point admits an actual upper divisor basis whose
reduction is the original distinguished marking. -/
theorem points_nonempty (i : Level R) (K : Type)
    [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    Nonempty (Points R i K) := by
  exact nonemptyFibreOfSurjective
    ((universalDrinfeldForget R (show (baseLevel R).1 ≤ i.1 from i.2)).forget (T := K))
    (universalDrinfeldForget_geometric_surjective R
      (show (baseLevel R).1 ≤ i.1 from i.2) K)
    ((universalDrinfeldLevelModuliDatum R 3).map
      (Algebra.ofId (CoordinateRing R) K) (distinguishedDrinfeldPoint R))

/-- The geometric basis lift gives a point of the actual representing fibre. -/
theorem fibrePoints_nonempty (i : Level R) (K : Type)
    [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    Nonempty (FibrePoints R i K) := by
  obtain ⟨x⟩ := points_nonempty R i K
  exact ⟨pointEquiv R i K x⟩

end VasiuICM.StandardModularDistinguishedCompatible

#check VasiuICM.StandardModularDistinguishedCompatible.points_nonempty
