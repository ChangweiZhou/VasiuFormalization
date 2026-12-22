import RequestProject.Vasiu.AbelianSchemeBaseChange
import RequestProject.Vasiu.RefinedTensorChartSectionSquare

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The constructed section is literally the identity of the original
base-changed abelian scheme, not a separately chosen tensor-model section. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S) (g : T ⟶ S)

theorem originalSectionBaseChange_eq_baseChange_one :
    IdentityChart.originalSectionBaseChange A.hom A.one
      A.toCommGroupSchemeOver.one_hom g = (A.baseChange g).one := by
  apply pullback.hom_ext
  · simp only [IdentityChart.originalSectionBaseChange, pullback.lift_fst,
      A.baseChange_one_comp_fst]
  · simp only [IdentityChart.originalSectionBaseChange, pullback.lift_snd,
      A.baseChange_one_comp_snd]
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalSectionBaseChange_eq_baseChange_one
