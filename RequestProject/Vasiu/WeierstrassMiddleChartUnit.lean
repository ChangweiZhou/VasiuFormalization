import RequestProject.Vasiu.FilteredWeierstrassCubic

noncomputable section
universe u v
namespace VasiuICM

/-- On the cubic chart where the middle coordinate is one, the constant
coordinate is a unit. This is valid over arbitrary rings, not only at points.
It is the algebraic reason that the other two standard cubic charts suffice. -/
theorem filteredWeierstrassCubic_middle_chart_isUnit
    {R : Type u} {B : Type v} [CommRing R] [CommRing B]
    (ρ : R →+* B) (a1 a2 a3 a4 a6 : R) (z y : B)
    (hz : MvPolynomial.eval₂Hom ρ ![z,1,y]
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0) : IsUnit z := by
  have hh : y^2*z - 1 - ρ a1*(z*y) - ρ a2*z - ρ a3*(z^2*y) -
      ρ a4*z^2 - ρ a6*z^3 = 0 := by
    simpa only [filteredWeierstrassCubic,map_sub,map_mul,map_pow,MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,one_pow,mul_one] using! hz
  apply isUnit_iff_exists_inv.mpr
  refine ⟨y^2 - ρ a1*y - ρ a2 - ρ a3*z*y - ρ a4*z - ρ a6*z^2, ?_⟩
  calc
    _ = (y^2*z - 1 - ρ a1*(z*y) - ρ a2*z - ρ a3*(z^2*y) -
      ρ a4*z^2 - ρ a6*z^3) + 1 := by ring
    _ = 1 := by rw [hh,zero_add]

end VasiuICM
#print axioms VasiuICM.filteredWeierstrassCubic_middle_chart_isUnit
