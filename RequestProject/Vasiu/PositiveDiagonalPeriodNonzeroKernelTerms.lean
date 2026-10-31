import RequestProject.Vasiu.PositiveDiagonalPeriodTraceGerm

/-! Actual nonzero kernel points and finite trace splitting at the origin. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice

 theorem positiveDiagonalPeriod_kernelPoint_ne_zero
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d) (k : Fin d) (hk : k.val ≠ 0) :
    uniformizationAddHom J ((k.val:ℂ)/(d:ℂ)) ≠ 0 := by
  intro h
  exact positiveDiagonalPeriod_fraction_not_mem J d hd k hk
    ((uniformizationAddHom_eq_zero_iff J _).mp h)

 theorem positiveDiagonalPeriod_sum_zero_nonzero
    (d : ℕ) (hd : 0 < d) {A : Type*} [AddCommMonoid A] (f : Fin d → A) :
    (∑ k : Fin d, f k) = f ⟨0,hd⟩ + ∑ k : {k : Fin d // k.val ≠ 0}, f k := by
  classical
  have hzero : (∑ k : {k : Fin d // k.val = 0}, f k) = f ⟨0,hd⟩ := by
    rw [← Finset.sum_subtype {⟨0,hd⟩}
      (show ∀ k : Fin d, k ∈ ({⟨0,hd⟩} : Finset (Fin d)) ↔ k.val = 0 from by
        intro k
        simp only [Finset.mem_singleton]
        exact Fin.ext_iff) f]
    simp
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin d => k.val = 0) f,hzero]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriod_kernelPoint_ne_zero
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriod_sum_zero_nonzero
