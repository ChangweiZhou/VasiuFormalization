import RequestProject.Vasiu.OriginalAffineRestrictionMapExtension
import RequestProject.Vasiu.FiniteTensorRingElementDescent

-- Mathlib v4.31: elaboration here is slower.
set_option maxHeartbeats 1000000

-- Mathlib v4.31: instance search for these tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

/-! Genuine original section denominators lift while the SAME chosen
restriction map is extended, retaining both literal original readbacks. -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

 theorem finiteAffineRestriction_denominators_descend
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (hD : D.FG)
    (F : A.FiniteAffineRestrictionMapData M D)
    (a : A.AffineFamilyRestrictionIndex U)
    {κ : Type w} [Fintype κ] (b : κ → Γ(A.carrier,(U a.1.1).1)) :
    ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
      ∃ y : κ → E ⊗[R0] M.model a.1.1,
        (∀ i, M.iso a.1.1 (tensorCoefficientMap E (y i)) = b i) ∧
        ∀ i, M.iso a.1.2 (tensorCoefficientMap E
          (coefficientStageScalarMapExtension hDE (F.map a) (y i))) =
          (A.carrier.presheaf.map (homOfLE a.2).op) (b i) := by
  letI := A.hom.sectionsAlgebra (U a.1.1).1
  letI := A.hom.sectionsAlgebra (U a.1.2).1
  classical
  obtain ⟨E,hDE,hE,y,hy⟩ := finite_tensor_ring_elements_descend D hD
    (fun i => (M.iso a.1.1).symm (b i))
  have hread (i : κ) : M.iso a.1.1 (tensorCoefficientMap E (y i)) = b i := by
    rw [hy i]
    exact (M.iso a.1.1).apply_symm_apply (b i)
  refine ⟨E,hDE,hE,y,?_,?_⟩
  · exact hread
  · intro i
    have hh := (F.extend hDE).readback a (y i)
    change M.iso a.1.2 (tensorCoefficientMap E
      (coefficientStageScalarMapExtension hDE (F.map a) (y i))) = _ at hh
    exact hh.trans (congrArg (A.carrier.presheaf.map (homOfLE a.2).op) (hread i))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineRestriction_denominators_descend
