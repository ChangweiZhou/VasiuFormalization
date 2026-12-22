import RequestProject.Vasiu.GeometricResidualChangeMatrix

/-! Faithfulness of the literal residual column combinations of a genuine
geometric Drinfeld basis. In particular the produced residual change matrix
is unique; no torsor action or transitivity premise is supplied. -/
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
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
variable (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q)

include hb in
theorem geometricBasis_matrix_eq_of_columns (hn : 2 ≤ n)
    (A B : Matrix (Fin 2) (Fin 2) (ZMod n))
    (h0 : G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
      (A 0 0).val (A 1 0).val =
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q (B 0 0).val (B 1 0).val)
    (h1 : G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
      (A 0 1).val (A 1 1).val =
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q (B 0 1).val (B 1 1).val) : A=B := by
  have ht := hb.generators_pow_eq_one G (𝟙 _) hn
  have hinj := G.geometricBasis_indexHom_injective P Q hb ht.1 ht.2
  have hc0 : (A 0 0,A 1 0)=(B 0 0,B 1 0) := by
    apply_fun Multiplicative.ofAdd using Multiplicative.ofAdd.injective
    apply hinj
    rw [G.drinfeldIndexHom_apply,G.drinfeldIndexHom_apply]
    exact congrArg schemeHomOverToOverHom h0
  have hc1 : (A 0 1,A 1 1)=(B 0 1,B 1 1) := by
    apply_fun Multiplicative.ofAdd using Multiplicative.ofAdd.injective
    apply hinj
    rw [G.drinfeldIndexHom_apply,G.drinfeldIndexHom_apply]
    exact congrArg schemeHomOverToOverHom h1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst hc0
  · exact congrArg Prod.fst hc1
  · exact congrArg Prod.snd hc0
  · exact congrArg Prod.snd hc1

include hb in
theorem geometricBasis_existsUnique_residual_matrix (hn : 2 ≤ n)
    (P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
    (hb' : G.IsDrinfeldBasisOver n (𝟙 _) P' Q') :
    ∃! A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n),
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (A.val 0 0).val (A.val 1 0).val = P' ∧
      G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (A.val 0 1).val (A.val 1 1).val = Q' := by
  obtain ⟨A,hA⟩ := G.geometricBasis_exists_residual_matrix P Q P' Q' hb hb' hn
  refine ⟨A,hA,?_⟩
  intro B hB
  apply Units.ext
  exact G.geometricBasis_matrix_eq_of_columns P Q hb hn B.val A.val
    (hB.1.trans hA.1.symm) (hB.2.trans hA.2.symm)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_matrix_eq_of_columns
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_existsUnique_residual_matrix
