import RequestProject.Vasiu.FiniteEtaleInvariantQuotientProjection
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Ideal.Pointwise

/-! orbit fibres and closed/surjective topology of the ACTUAL
finite invariant quotient. No freeness/disjoint-graphs condition.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Pointwise
namespace VasiuICM.FiniteGroupQuotient
variable (O A : Type) [CommRing O] [CommRing A] [Algebra O A]
variable (G : Type) [Group G] [Finite G] [MulSemiringAction G A]
  [SMulCommClass G O A]

/-- The inverse in this formula matches the existing left `specAction`.
There is no assumed global PrimeSpectrum action instance. -/
def invariantSpectrumAction (g : G) (x : PrimeSpectrum A) : PrimeSpectrum A :=
  PrimeSpectrum.comap (MulSemiringAction.toRingHom G A g⁻¹) x

theorem invariantSpectrumAction_asIdeal (g : G) (x : PrimeSpectrum A) :
    (invariantSpectrumAction A G g x).asIdeal = g • x.asIdeal := by
  ext a
  change g⁻¹ • a ∈ x.asIdeal ↔ a ∈ g • x.asIdeal
  exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.symm

/-- Ring-level orbit preservation, using literal invariant elements. -/
theorem invariantSpectrumAction_comap (g : G) (x : PrimeSpectrum A) :
    PrimeSpectrum.comap (algebraMap (invariantSubalgebra O A G) A)
        (invariantSpectrumAction A G g x) =
      PrimeSpectrum.comap (algebraMap (invariantSubalgebra O A G) A) x := by
  apply PrimeSpectrum.ext
  ext a
  change g⁻¹ • (a : A) ∈ x.asIdeal ↔ (a : A) ∈ x.asIdeal
  rw [a.property g⁻¹]

/-- Two primes of A lie over the same invariant prime iff they are in the
same ACTUAL group orbit, with the direction matching `specAction`. -/
theorem invariantQuotient_comap_fiber_iff (x y : PrimeSpectrum A) :
    PrimeSpectrum.comap (algebraMap (invariantSubalgebra O A G) A) x =
      PrimeSpectrum.comap (algebraMap (invariantSubalgebra O A G) A) y ↔
    ∃ g : G, y = invariantSpectrumAction A G g x := by
  constructor
  · intro hxy
    have hunder : x.asIdeal.under (invariantSubalgebra O A G) =
        y.asIdeal.under (invariantSubalgebra O A G) :=
      congrArg PrimeSpectrum.asIdeal hxy
    obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      (invariantSubalgebra O A G) A G x.asIdeal y.asIdeal hunder
    refine ⟨g, ?_⟩
    apply PrimeSpectrum.ext
    rw [invariantSpectrumAction_asIdeal]
    exact hg
  · rintro ⟨g,rfl⟩
    exact (invariantSpectrumAction_comap O A G g x).symm

/-- Exact pointwise identification with the project's existing action. -/
theorem specAction_apply_eq_invariantSpectrumAction (g : G) (x : PrimeSpectrum A) :
    (specAction O A G g).toHom x = invariantSpectrumAction A G g x := by
  rw [specAction_toHom]
  rfl

/-- Ready for generic saturated-open descent: same quotient fibre implies
existence of an actual scheme-action element carrying one point to the other. -/
theorem quotientProj_fiber_iff_orbit (x y : affineModel A) :
    quotientProj O A G x = quotientProj O A G y ↔
      ∃ g : G, y = (specAction O A G g).toHom x := by
  change PrimeSpectrum.comap (algebraMap (invariantSubalgebra O A G) A) x =
    PrimeSpectrum.comap (algebraMap (invariantSubalgebra O A G) A) y ↔ _
  rw [invariantQuotient_comap_fiber_iff]
  simp only [specAction_apply_eq_invariantSpectrumAction]

/-- Integrality, not freeness or flatness, supplies the closed quotient map. -/
theorem quotientProj_isClosedMap : IsClosedMap (quotientProj O A G) := by
  change IsClosedMap (PrimeSpectrum.comap (algebraMap (invariantSubalgebra O A G) A))
  exact PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (Algebra.isIntegral_def.mp (isIntegral_over_invariantSubalgebra O A G))

/-- This is the existing lying-over theorem exposed as a point function. -/
theorem quotientProj_points_surjective : Function.Surjective (quotientProj O A G) :=
  (invariantQuotientProjection_surjective O A G).1

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.invariantQuotient_comap_fiber_iff
#print axioms VasiuICM.FiniteGroupQuotient.quotientProj_fiber_iff_orbit
#print axioms VasiuICM.FiniteGroupQuotient.quotientProj_isClosedMap
#print axioms VasiuICM.FiniteGroupQuotient.quotientProj_points_surjective
