import RequestProject.Vasiu.GeometricResidualMatrixUniqueness
import RequestProject.Vasiu.ModularMatrixSectionReduction
import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasis

/-! The UNIQUE residual change matrix between two genuine upper bases
reduces to the identity when their literal lowered bases agree. This is a
consequence of native column faithfulness, not a kernel-action premise. -/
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
variable {n m : ℕ} [NeZero n] [NeZero m]
variable [Etale (G.torsion n).hom] [Etale (G.torsion m).hom]

theorem geometricBasis_residual_matrix_reduces_one
    (hn : 2 ≤ n) (hm : 2 ≤ m) (h : n ∣ m)
    (P Q P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
    (hb : G.IsDrinfeldBasisOver m (𝟙 _) P Q)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (hA0 : G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
      (A.val 0 0).val (A.val 1 0).val = P')
    (hA1 : G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
      (A.val 0 1).val (A.val 1 1).val = Q')
    (hP : G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) P' =
      G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) P)
    (hQ : G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) Q' =
      G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) Q) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod n)) A = 1 := by
  let P0 := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) P
  let Q0 := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) Q
  have hb0 : G.IsDrinfeldBasisOver n (𝟙 _) P0 Q0 := hb.lower G hm h
  have ht := hb0.generators_pow_eq_one G (𝟙 _) hn
  have hc0 := congrArg (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n)) hA0
  have hc1 := congrArg (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n)) hA1
  rw [G.modularColumn_lower_readback (𝟙 _) h P Q (m/n) ht.1 ht.2] at hc0 hc1
  have hv : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have hid0 : G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P0 Q0
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 0).val
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0).val = P0 := by
    apply (schemeHomOverEquivOverHom (𝟙 _) G.hom).injective
    change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
    rw [G.toAnthropicRelativeGroupLaw_linComb]
    simp [hv]
  have hid1 : G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P0 Q0
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod n)) 0 1).val
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 1).val = Q0 := by
    apply (schemeHomOverEquivOverHom (𝟙 _) G.hom).injective
    change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
    rw [G.toAnthropicRelativeGroupLaw_linComb]
    simp [hv]
  apply Units.ext
  apply G.geometricBasis_matrix_eq_of_columns P0 Q0 hb0 hn
  · exact hc0.trans (hP.trans hid0.symm)
  · exact hc1.trans (hQ.trans hid1.symm)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_residual_matrix_reduces_one
