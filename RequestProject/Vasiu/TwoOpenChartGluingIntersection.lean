import RequestProject.Vasiu.TwoOpenChartGluingOver

/-! The intersection of the two native wide-pushout charts is exactly the
image of the actual common open. No intersection property is supplied. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
variable {Q01 : Scheme.{u}} {Q : Fin 2 → Scheme.{u}}
variable (e : ∀ b, Q01 ⟶ Q b) [∀ b, IsOpenImmersion (e b)]

theorem twoOpenChartInclusion_eq_iff {b d : Fin 2} (hbd : b ≠ d)
    (x : Q b) (y : Q d) :
    twoOpenChartInclusion e b x = twoOpenChartInclusion e d y ↔
      ∃ z : Q01, e b z = x ∧ e d z = y := by
  constructor
  · intro h
    obtain ⟨k, fi, fj, z, hi, hj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (twoOpenChartDiagram e)).mp h
    cases fi with
    | id =>
      cases fj
      exact (hbd rfl).elim
    | init =>
      cases fj with
      | init => exact ⟨z, hi, hj⟩
  · rintro ⟨z, rfl, rfl⟩
    change (e b ≫ twoOpenChartInclusion e b) z =
      (e d ≫ twoOpenChartInclusion e d) z
    rw [WidePushout.arrow_ι, WidePushout.arrow_ι]

theorem twoOpenChartInclusion_mem_range_iff {b d : Fin 2} (hbd : b ≠ d)
    (x : Q b) :
    twoOpenChartInclusion e b x ∈ Set.range (twoOpenChartInclusion e d) ↔
      x ∈ Set.range (e b) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := (twoOpenChartInclusion_eq_iff e hbd x y).mp hy.symm
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨e d z, ((twoOpenChartInclusion_eq_iff e hbd (e b z) (e d z)).mpr
      ⟨z, rfl, rfl⟩).symm⟩

#print axioms twoOpenChartInclusion_eq_iff
#print axioms twoOpenChartInclusion_mem_range_iff
end VasiuICM
