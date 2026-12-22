import RequestProject.Vasiu.OriginalAffineModelRestrictions

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaboration here is slower.
set_option maxHeartbeats 1000000

/-! Identity and composition for the ACTUAL original restrictions after the
chosen polynomial-model comparisons. No cocycle is assumed. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} (M : A.FiniteAffineFamilyPolynomialModelData U R0)

theorem finiteAffineModelRestriction_id (i : ι) :
    A.finiteAffineModelRestriction M ⟨(i,i),le_rfl⟩ = AlgHom.id R _ := by
  letI := A.hom.sectionsAlgebra (U i).1
  apply AlgHom.ext
  intro z
  apply (M.iso i).injective
  rw [A.finiteAffineModelRestriction_readback M ⟨(i,i),le_rfl⟩]
  have he : A.carrier.presheaf.map (homOfLE (show (U i).1 ≤ (U i).1 from le_rfl)).op =
      𝟙 (A.carrier.presheaf.obj (Opposite.op (U i).1)) := by simp
  rw [he]
  rfl

theorem finiteAffineModelRestriction_comp (i j k : ι)
    (hji : (U j).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1) :
    (A.finiteAffineModelRestriction M ⟨(j,k),hkj⟩).comp
      (A.finiteAffineModelRestriction M ⟨(i,j),hji⟩) =
      A.finiteAffineModelRestriction M ⟨(i,k),hkj.trans hji⟩ := by
  letI := A.hom.sectionsAlgebra (U i).1
  letI := A.hom.sectionsAlgebra (U j).1
  letI := A.hom.sectionsAlgebra (U k).1
  apply AlgHom.ext
  intro z
  apply (M.iso k).injective
  change M.iso k (A.finiteAffineModelRestriction M ⟨(j,k),hkj⟩
    (A.finiteAffineModelRestriction M ⟨(i,j),hji⟩ z)) = _
  rw [A.finiteAffineModelRestriction_readback M ⟨(j,k),hkj⟩,
    A.finiteAffineModelRestriction_readback M ⟨(i,j),hji⟩,
    A.finiteAffineModelRestriction_readback M ⟨(i,k),hkj.trans hji⟩]
  have hc : (homOfLE hji).op ≫ (homOfLE hkj).op = (homOfLE (hkj.trans hji)).op :=
    Subsingleton.elim _ _
  have hm := A.carrier.presheaf.map_comp (homOfLE hji).op (homOfLE hkj).op
  rw [hc] at hm
  exact (ConcreteCategory.congr_hom hm (M.iso i z)).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineModelRestriction_id
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineModelRestriction_comp
