import RequestProject.Vasiu.P3BFFeasibilityBoundary

/-!
# P3B-F feasibility regression

This regression checks only the prerequisite inventory and explicit degree
range.  It does not assert or construct a Faltings comparison.
-/

namespace VasiuICM.P3B

universe u

theorem faltings_probe_keeps_actual_torsion_input
    {R : CommRingCat.{u}}
    (D : FaltingsIntegralComparisonPrerequisites R) :
    AbelianSchemeTorsionFiniteFlatTheorem D.abelianScheme D.p :=
  D.torsionFiniteFlat_is_derived

theorem faltings_probe_exposes_actual_pdivisible_tower
    {R : CommRingCat.{u}}
    (D : FaltingsIntegralComparisonPrerequisites R) :
    Nonempty (PDivisibleGroup (AlgebraicGeometry.Spec R) D.p) :=
  ⟨D.abelianScheme.pDivisibleGroup_of_isogeny D.p D.isogeny⟩

theorem faltings_probe_keeps_degree_bound
    {R : CommRingCat.{u}}
    (D : FaltingsIntegralComparisonPrerequisites R) (i : ℕ)
    (hi : comparisonDegreeBound D.p i) :
    i ≤ 2 * (D.p - 2) :=
  D.degree_bound_is_explicit i hi

end VasiuICM.P3B
