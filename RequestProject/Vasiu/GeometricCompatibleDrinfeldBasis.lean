import RequestProject.Vasiu.GeometricResidualChangeMatrix
import RequestProject.Vasiu.GeneralLinearModularReduction
import RequestProject.Vasiu.ModularMatrixSectionReduction
import RequestProject.Vasiu.IntrinsicDrinfeldBasisMatrix
import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasis

/-! Two genuine geometric bases at divisible levels yield a genuine upper
basis restricting to the prescribed lower one. Matrix lifting is constructed,
not supplied, and all combinations retain the original graph-basis predicate. -/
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

theorem geometricBasis_exists_compatible_upper (hn : 2 ≤ n) (hm : 2 ≤ m) (h : n ∣ m)
    (P Q A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
    (hb : G.IsDrinfeldBasisOver m (𝟙 _) P Q)
    (hA : G.IsDrinfeldBasisOver n (𝟙 _) A B) :
    ∃ U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom,
      G.IsDrinfeldBasisOver m (𝟙 _) U V ∧
      G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) U = A ∧
      G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) V = B := by
  let P0 := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) P
  let Q0 := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n) Q
  have hb0 : G.IsDrinfeldBasisOver n (𝟙 _) P0 Q0 := hb.lower G hm h
  have ht := hb0.generators_pow_eq_one G (𝟙 _) hn
  obtain ⟨C,hC⟩ := G.geometricBasis_exists_residual_matrix P0 Q0 A B hb0 hA hn
  obtain ⟨D,hD⟩ := IntegralMatrixReduction.generalLinear_modular_reduction_surjective h C
  refine ⟨G.matrixFirstSection (𝟙 _) P Q D.val,
    G.matrixSecondSection (𝟙 _) P Q D.val,hb.matrix G hm D,?_,?_⟩
  · change G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n)
      (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (D.val 0 0).val (D.val 1 0).val) = A
    rw [G.modularColumn_lower_readback (𝟙 _) h P Q (m/n) ht.1 ht.2]
    have h0 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => M.val 0 0) hD
    have h1 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => M.val 1 0) hD
    change ZMod.castHom h (ZMod n) (D.val 0 0) = C.val 0 0 at h0
    change ZMod.castHom h (ZMod n) (D.val 1 0) = C.val 1 0 at h1
    rw [h0,h1]
    exact hC.1
  · change G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (m/n)
      (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (D.val 0 1).val (D.val 1 1).val) = B
    rw [G.modularColumn_lower_readback (𝟙 _) h P Q (m/n) ht.1 ht.2]
    have h0 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => M.val 0 1) hD
    have h1 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => M.val 1 1) hD
    change ZMod.castHom h (ZMod n) (D.val 0 1) = C.val 0 1 at h0
    change ZMod.castHom h (ZMod n) (D.val 1 1) = C.val 1 1 at h1
    rw [h0,h1]
    exact hC.2

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_exists_compatible_upper
