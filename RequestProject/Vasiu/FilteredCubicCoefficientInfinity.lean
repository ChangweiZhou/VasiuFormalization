import RequestProject.Vasiu.HomogeneousCubicChartCoefficientMap
import RequestProject.Vasiu.FilteredCubicInfinityRingReadback

/-! Coefficient change preserves the literal filtered equation and normalized
infinity evaluation. These are chart-ring statements, not yet global gluing. -/
noncomputable section
universe u v
open AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

theorem filteredWeierstrassCubic_map (ρ : R →+* S) (a1 a2 a3 a4 a6 : R) :
    MvPolynomial.map ρ (filteredWeierstrassCubic a1 a2 a3 a4 a6) =
      filteredWeierstrassCubic (ρ a1) (ρ a2) (ρ a3) (ρ a4) (ρ a6) := by
  simp only [filteredWeierstrassCubic,map_sub,map_mul,map_pow,
    MvPolynomial.map_X,MvPolynomial.map_C]

def filteredCubicInfinityEvaluation (a1 a2 a3 a4 a6 : R) :
    HomogeneousCubicChartRing (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 →+* R :=
  homogeneousCubicChartEvaluation _ _ 2 (RingHom.id R) ![0,0,1] rfl
    (filteredCubic_infinity_eval_zero a1 a2 a3 a4 a6)

theorem filteredCubicInfinityEvaluation_eq_native
    (U : AlgebraicGeometry.Scheme.{u}) (a1 a2 a3 a4 a6 : Γ(U,⊤)) :
    filteredCubicInfinityEvaluation a1 a2 a3 a4 a6 =
      filteredCubicInfinityCoefficientMap U a1 a2 a3 a4 a6 := by
  apply homogeneousCubicChart_ringHom_ext _ _ 2
  · intro r
    simp only [filteredCubicInfinityEvaluation,homogeneousCubicChartEvaluation_constant,
      RingHom.id_apply,filteredCubicInfinityCoefficientMap_constant]
  · intro i
    simp only [filteredCubicInfinityEvaluation,homogeneousCubicChartEvaluation_coordinate,
      filteredCubicInfinityCoefficientMap_coordinate]

theorem filteredCubicInfinityEvaluation_coefficient (ρ : R →+* S)
    (a1 a2 a3 a4 a6 : R)
    (hz : MvPolynomial.eval₂Hom (RingHom.id S) ![0,0,1]
      (MvPolynomial.map ρ (filteredWeierstrassCubic a1 a2 a3 a4 a6)) = 0) :
    (homogeneousCubicChartEvaluation _
      ((filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6).map ρ) 2
      (RingHom.id S) ![0,0,1] rfl hz).comp
      (homogeneousCubicChartCoefficientMap ρ _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2) =
    ρ.comp (filteredCubicInfinityEvaluation a1 a2 a3 a4 a6) := by
  apply homogeneousCubicChart_ringHom_ext _ _ 2
  · intro r
    simp only [RingHom.comp_apply,homogeneousCubicChartCoefficientMap_constant,
      homogeneousCubicChartEvaluation_constant,filteredCubicInfinityEvaluation,RingHom.id_apply]
  · intro i
    simp only [RingHom.comp_apply,homogeneousCubicChartCoefficientMap_coordinate,
      homogeneousCubicChartEvaluation_coordinate,filteredCubicInfinityEvaluation]
    fin_cases i <;> simp

theorem filteredCubicInfinity_mapped_eval_zero (ρ : R →+* S)
    (a1 a2 a3 a4 a6 : R) :
    MvPolynomial.eval₂Hom (RingHom.id S) ![0,0,1]
      (MvPolynomial.map ρ (filteredWeierstrassCubic a1 a2 a3 a4 a6)) = 0 := by
  rw [filteredWeierstrassCubic_map]
  exact filteredCubic_infinity_eval_zero _ _ _ _ _
end VasiuICM
#print axioms VasiuICM.filteredWeierstrassCubic_map
#print axioms VasiuICM.filteredCubicInfinityEvaluation_eq_native
#print axioms VasiuICM.filteredCubicInfinityEvaluation_coefficient
#print axioms VasiuICM.filteredCubicInfinity_mapped_eval_zero
