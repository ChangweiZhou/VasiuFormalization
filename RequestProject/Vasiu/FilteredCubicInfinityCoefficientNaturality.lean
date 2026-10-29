import RequestProject.Vasiu.FilteredCubicCoefficientMap

/-! The actual infinity section is natural for the actual filtered cubic
coefficient morphism, including the affine-scheme Γ normalization. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem filteredCubicInfinityEvaluation_filteredCoefficient
    {R S : Type u} [CommRing R] [CommRing S] (ρ : R →+* S)
    (a1 a2 a3 a4 a6 : R) :
    (filteredCubicInfinityEvaluation (ρ a1) (ρ a2) (ρ a3) (ρ a4) (ρ a6)).comp
      (filteredCubicChartCoefficientMap ρ a1 a2 a3 a4 a6 2) =
    ρ.comp (filteredCubicInfinityEvaluation a1 a2 a3 a4 a6) := by
  apply homogeneousCubicChart_ringHom_ext _ _ 2
  · intro r
    simp only [RingHom.comp_apply,filteredCubicChartCoefficientMap,
      homogeneousCubicChartCoefficientMapOfEq_constant,filteredCubicInfinityEvaluation,
      homogeneousCubicChartEvaluation_constant,RingHom.id_apply]
  · intro i
    simp only [RingHom.comp_apply,filteredCubicChartCoefficientMap,
      homogeneousCubicChartCoefficientMapOfEq_coordinate,filteredCubicInfinityEvaluation,
      homogeneousCubicChartEvaluation_coordinate]
    fin_cases i <;> simp

theorem filteredCubicInfinityChart_eq_evaluation (U : Scheme.{u})
    (a1 a2 a3 a4 a6 : Γ(U,⊤)) :
    filteredCubicInfinityChart U a1 a2 a3 a4 a6 = U.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (filteredCubicInfinityEvaluation a1 a2 a3 a4 a6)) := rfl

@[reassoc] theorem filteredCubicInfinityChart_coefficient_naturality
    {U W : Scheme.{u}} (k : W ⟶ U) (a1 a2 a3 a4 a6 : Γ(U,⊤)) :
    filteredCubicInfinityChart W (k.appTop a1) (k.appTop a2) (k.appTop a3)
      (k.appTop a4) (k.appTop a6) ≫
      Spec.map (CommRingCat.ofHom (filteredCubicChartCoefficientMap
        k.appTop.hom a1 a2 a3 a4 a6 2)) =
    k ≫ filteredCubicInfinityChart U a1 a2 a3 a4 a6 := by
  rw [filteredCubicInfinityChart_eq_evaluation,filteredCubicInfinityChart_eq_evaluation,
    Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,
    filteredCubicInfinityEvaluation_filteredCoefficient,
    CommRingCat.ofHom_comp,Spec.map_comp,← Category.assoc]
  change (W.toSpecΓ ≫ Spec.map k.appTop) ≫
      Spec.map (CommRingCat.ofHom (filteredCubicInfinityEvaluation a1 a2 a3 a4 a6)) =
    k ≫ U.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (filteredCubicInfinityEvaluation a1 a2 a3 a4 a6))
  rw [← Scheme.toSpecΓ_naturality]
  exact Category.assoc _ _ _

@[reassoc] theorem filteredCubicInfinity_coefficient_naturality
    {U W : Scheme.{u}} (k : W ⟶ U) (a1 a2 a3 a4 a6 : Γ(U,⊤)) :
    filteredCubicInfinity W (k.appTop a1) (k.appTop a2) (k.appTop a3)
      (k.appTop a4) (k.appTop a6) ≫
      filteredCubicCoefficientMap k.appTop.hom a1 a2 a3 a4 a6 =
    k ≫ filteredCubicInfinity U a1 a2 a3 a4 a6 := by
  unfold filteredCubicInfinity
  rw [Category.assoc,filteredCubicCoefficientMap_chart,← Category.assoc,
    filteredCubicInfinityChart_coefficient_naturality,Category.assoc]
end VasiuICM
#print axioms VasiuICM.filteredCubicInfinityEvaluation_filteredCoefficient
#print axioms VasiuICM.filteredCubicInfinityChart_eq_evaluation
#print axioms VasiuICM.filteredCubicInfinityChart_coefficient_naturality
#print axioms VasiuICM.filteredCubicInfinity_coefficient_naturality
