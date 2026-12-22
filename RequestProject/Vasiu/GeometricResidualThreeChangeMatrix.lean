import RequestProject.Vasiu.GeometricDrinfeldIndexHom
import RequestProject.Vasiu.ResidualThreeIndexMatrix
import RequestProject.External.FLT.IntegerMatrixLifting

/-! The residual change matrix is PRODUCED from two actual geometric full
three-bases, then lifted by the checked integral lifting theorem. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of K)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable [Etale (G.torsion 3).hom]
variable (P Q P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
variable (hb : G.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
variable (hb' : G.IsDrinfeldBasisOver 3 (𝟙 _) P' Q')

include hb hb' in
theorem geometricBasis_exists_residualThree_matrix :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (A.val 0 0).val (A.val 1 0).val = P' ∧
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (A.val 0 1).val (A.val 1 1).val = Q' := by
  have ht := hb.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  have ht' := hb'.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  let F := G.drinfeldIndexHom (𝟙 _) P Q ht.1 ht.2
  let H := G.drinfeldIndexHom (𝟙 _) P' Q' ht'.1 ht'.2
  obtain ⟨z,hz⟩ := G.geometricBasis_indexHom_span P Q hb ht.1 ht.2
    (by decide : 2 ≤ 3) P' ht'.1
  obtain ⟨w,hw⟩ := G.geometricBasis_indexHom_span P Q hb ht.1 ht.2
    (by decide : 2 ≤ 3) Q' ht'.2
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![z.1,w.1;z.2,w.2]
  have h0 : F (Multiplicative.ofAdd (M 0 0,M 1 0)) = H (Multiplicative.ofAdd (1,0)) := by
    simpa [F,H,M,drinfeldIndexHom,ZMod.val_one_eq_one_mod] using! hz
  have h1 : F (Multiplicative.ofAdd (M 0 1,M 1 1)) = H (Multiplicative.ofAdd (0,1)) := by
    simpa [F,H,M,drinfeldIndexHom,ZMod.val_one_eq_one_mod] using! hw
  have hu : IsUnit M := DrinfeldMatrixIndex.isUnit_matrix_of_indexHom_columns F H
    (G.geometricBasis_indexHom_injective P' Q' hb' ht'.1 ht'.2) M h0 h1
  refine ⟨hu.unit, ?_, ?_⟩
  · apply (schemeHomOverEquivOverHom (𝟙 _) G.hom).injective
    change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
    rw [← G.drinfeldIndexHom_apply (𝟙 _) P Q ht.1 ht.2
      (hu.unit.val 0 0,hu.unit.val 1 0)]
    simpa [hu.unit_spec,M] using! hz
  · apply (schemeHomOverEquivOverHom (𝟙 _) G.hom).injective
    change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
    rw [← G.drinfeldIndexHom_apply (𝟙 _) P Q ht.1 ht.2
      (hu.unit.val 0 1,hu.unit.val 1 1)]
    simpa [hu.unit_spec,M] using! hw

include hb hb' in
theorem geometricBasis_exists_integral_three_alignment :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      let B := Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) A
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (B.val 0 0).val (B.val 1 0).val = P' ∧
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (B.val 0 1).val (B.val 1 1).val = Q' := by
  obtain ⟨B,hB⟩ := G.geometricBasis_exists_residualThree_matrix P Q P' Q' hb hb'
  obtain ⟨A,hA⟩ := IntegerMatrixLifting.generalLinear_mod_three_surjective B
  refine ⟨A, ?_⟩
  dsimp only
  rw [hA]
  exact hB

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_exists_residualThree_matrix
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_exists_integral_three_alignment
