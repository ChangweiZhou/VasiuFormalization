import RequestProject.Vasiu.OriginalLimitGeometricCoherentOrbit
import RequestProject.Vasiu.AwayPrincipalLevelCoherentOrbitLift

/-! Actual geometric orbit coverage of each original limit-projection fibre
by the ORIGINAL K(i), with no supplied orbit/compatibility hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (K : Type) [Field K] [IsAlgClosed K]
  [Algebra (CoordinateRing ((basePrime p hp).localRing)) K]

theorem awayPrincipalLevelOriginalLimit_geometric_orbit
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (u v : Spec (CommRingCat.of K) ⟶ originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing))
    (hu : u ≫ originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing ((basePrime p hp).localRing)) K)))
    (hv : v ≫ originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing ((basePrime p hp).localRing)) K)))
    (hi : u ≫ originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i =
      v ≫ originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i) :
    ∃ g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val,
      u ≫ (awayPrincipalThreeOriginalLimitAction p hp hp5
        (awayPrincipalLevelToThree p hp i.val.val i.property g)).asIso.hom.left = v := by
  have h3 := originalLimit_projection_three_eq_of_projection_eq
    ((basePrime p hp).localRing) K u v i hi
  obtain ⟨c,hc,hci⟩ := originalLimit_geometric_exists_coherent_orbit
    ((basePrime p hp).localRing) K u v hu hv h3
  obtain ⟨g,hg⟩ := awayPrincipalLevel_exists_coherent_orbit_lift p hp hp5 i c (hci i hi)
  exact ⟨g,by rw [hg]; exact hc⟩

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevelOriginalLimit_geometric_orbit
