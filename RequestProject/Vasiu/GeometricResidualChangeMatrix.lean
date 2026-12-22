import RequestProject.Vasiu.GeometricDrinfeldIndexHom
import RequestProject.Vasiu.ResidualModularIndexMatrix

/-! The residual change matrix is PRODUCED from two actual geometric full
n-bases, using finite-ring bijectivity rather than a field assumption. -/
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
variable {n : ℕ} [NeZero n] [Etale (G.torsion n).hom]
variable (P Q P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
variable (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q)
variable (hb' : G.IsDrinfeldBasisOver n (𝟙 _) P' Q')

include hb hb' in
theorem geometricBasis_exists_residual_matrix (hn : 2 ≤ n) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n),
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (A.val 0 0).val (A.val 1 0).val = P' ∧
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (A.val 0 1).val (A.val 1 1).val = Q' := by
  have hv : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have ht := hb.generators_pow_eq_one G (𝟙 _) hn
  have ht' := hb'.generators_pow_eq_one G (𝟙 _) hn
  let F := G.drinfeldIndexHom (𝟙 _) P Q ht.1 ht.2
  let H := G.drinfeldIndexHom (𝟙 _) P' Q' ht'.1 ht'.2
  obtain ⟨z,hz⟩ := G.geometricBasis_indexHom_span P Q hb ht.1 ht.2
    hn P' ht'.1
  obtain ⟨w,hw⟩ := G.geometricBasis_indexHom_span P Q hb ht.1 ht.2
    hn Q' ht'.2
  let M : Matrix (Fin 2) (Fin 2) (ZMod n) := !![z.1,w.1;z.2,w.2]
  have h0 : F (Multiplicative.ofAdd (M 0 0,M 1 0)) = H (Multiplicative.ofAdd (1,0)) := by
    simpa [F,H,M,drinfeldIndexHom,hv] using! hz
  have h1 : F (Multiplicative.ofAdd (M 0 1,M 1 1)) = H (Multiplicative.ofAdd (0,1)) := by
    simpa [F,H,M,drinfeldIndexHom,hv] using! hw
  have hu : IsUnit M := ResidualMatrixIndex.isUnit_matrix_of_indexHom_columns F H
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

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_exists_residual_matrix
