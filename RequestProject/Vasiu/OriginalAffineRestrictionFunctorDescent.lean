import RequestProject.Vasiu.OriginalAffineRestrictionMapsDescent
import RequestProject.Vasiu.OriginalAffineRestrictionEquationsDescent
import RequestProject.Vasiu.OriginalAffineRestrictionFunctorData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ONE actual original finite affine restriction diagram over a finite
coefficient enlargement, preserving its chosen model family and comparisons. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens) (R0 : Subalgebra ℤ R)

/-- Start with the SAME original polynomial models and an existing coefficient
stage; produce all restriction maps AND their genuine finite functor equations
over one enlargement. No diagram maps or equations are hypotheses. -/
theorem finite_affine_restriction_functor_descends
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D0 : Subalgebra R0 R) (hD0 : D0.FG) :
    ∃ D : Subalgebra R0 R, D0 ≤ D ∧ D.FG ∧
      Nonempty (A.FiniteAffineRestrictionFunctorData M D) := by
  obtain ⟨D,h0D,hD,⟨F⟩⟩ := A.finite_affine_restriction_maps_descend U R0 M D0 hD0
  obtain ⟨E,hDE,hE,hid⟩ := A.finite_affine_restriction_identities_descend M D hD F
  let F₁ := F.extend hDE
  obtain ⟨K,hEK,hK,hcomp⟩ := A.finite_affine_restriction_compositions_descend M E hE F₁
  let F₂ := F₁.extend hEK
  refine ⟨K,h0D.trans (hDE.trans hEK),hK,⟨{
    toFiniteAffineRestrictionMapData := F₂
    identity := ?_
    composition := ?_ }⟩⟩
  · intro i
    change coefficientStageScalarMapExtension hEK
      (coefficientStageScalarMapExtension hDE (F.map ⟨(i,i),le_rfl⟩)) = _
    rw [hid i,coefficientStageScalarMapExtension_id]
  · intro i j k hji hkj
    exact hcomp i j k hji hkj

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finite_affine_restriction_functor_descends
