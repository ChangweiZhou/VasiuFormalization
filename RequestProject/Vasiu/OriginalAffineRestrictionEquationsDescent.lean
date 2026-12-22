import RequestProject.Vasiu.OriginalAffineRestrictionCompositionAmbient
import RequestProject.Vasiu.OriginalAffineRestrictionMapExtension
import RequestProject.Vasiu.FiniteFamilyScalarMapEqualitiesDescent
import RequestProject.Vasiu.CoefficientStageScalarMapCoherence

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual identity and composition equations of the original restrictions
are witnessed at finite coefficient stages on the SAME extended maps. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} (M : A.FiniteAffineFamilyPolynomialModelData U R0)

abbrev AffineFamilyComposableRestrictions :=
  {ijk : ι × ι × ι // (U ijk.2.1).1 ≤ (U ijk.1).1 ∧
    (U ijk.2.2).1 ≤ (U ijk.2.1).1}

theorem finite_affine_restriction_identities_descend
    (D : Subalgebra R0 R) (hD : D.FG)
    (F : A.FiniteAffineRestrictionMapData M D) :
    ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
      ∀ i, coefficientStageScalarMapExtension hDE (F.map ⟨(i,i),le_rfl⟩) = AlgHom.id E _ := by
  obtain ⟨E,hDE,hE,hEq⟩ := finite_family_scalar_map_equalities_descend
    M.n (fun i => Ideal.span (Set.range (M.p i))) M.model D hD
    (fun i => F.map ⟨(i,i),le_rfl⟩) (fun i => AlgHom.id D (D ⊗[R0] M.model i))
    (fun i => by
      apply AlgHom.ext
      intro z
      change tensorCoefficientMap D (F.map ⟨(i,i),le_rfl⟩ z) = tensorCoefficientMap D z
      rw [F.ambient, A.finiteAffineModelRestriction_id M i]
      rfl)
  refine ⟨E,hDE,hE,?_⟩
  intro i
  exact (hEq i).trans (coefficientStageScalarMapExtension_id hDE)

theorem finite_affine_restriction_compositions_descend
    (D : Subalgebra R0 R) (hD : D.FG)
    (F : A.FiniteAffineRestrictionMapData M D) :
    ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
      ∀ i j k (hji : (U j).1 ≤ (U i).1) (hkj : (U k).1 ≤ (U j).1),
        (coefficientStageScalarMapExtension hDE (F.map ⟨(j,k),hkj⟩)).comp
          (coefficientStageScalarMapExtension hDE (F.map ⟨(i,j),hji⟩)) =
        coefficientStageScalarMapExtension hDE (F.map ⟨(i,k),hkj.trans hji⟩) := by
  classical
  let K := A.AffineFamilyComposableRestrictions (U := U)
  letI : Fintype K := Fintype.ofFinite _
  let left (z : K) := (F.map ⟨(z.1.2.1,z.1.2.2),z.2.2⟩).comp
    (F.map ⟨(z.1.1,z.1.2.1),z.2.1⟩)
  let right (z : K) := F.map ⟨(z.1.1,z.1.2.2),z.2.2.trans z.2.1⟩
  have heq (z : K) (x : D ⊗[R0] M.model z.1.1) :
      tensorCoefficientMap D (left z x) = tensorCoefficientMap D (right z x) :=
    A.finiteAffineRestriction_composition_ambient M F
      z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2 x
  obtain ⟨E,hDE,hE,hEq⟩ := finite_family_scalar_map_equalities_descend
    (fun z : K => M.n z.1.1) (fun z => Ideal.span (Set.range (M.p z.1.1)))
    (fun z => M.model z.1.2.2) D hD left right (fun z => AlgHom.ext (heq z))
  refine ⟨E,hDE,hE,?_⟩
  intro i j k hji hkj
  have hh := hEq ⟨(i,j,k),hji,hkj⟩
  dsimp only [left,right] at hh
  rw [coefficientStageScalarMapExtension_comp] at hh
  exact hh

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finite_affine_restriction_identities_descend
#print axioms VasiuICM.AbelianSchemeCore.finite_affine_restriction_compositions_descend
