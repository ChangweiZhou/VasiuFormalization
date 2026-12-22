import RequestProject.Vasiu.GeometricResidualThreeChangeMatrix
import RequestProject.Vasiu.IntegralMatrixResidualSectionReadback
import RequestProject.Vasiu.IntrinsicDrinfeldBasisMatrix
import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasis

/-! An arbitrary full n-basis is genuinely aligned to a prescribed original
full three-basis, using a produced integral matrix. No prescribed upper basis,
change-of-basis law, or section-lifting premise is supplied. -/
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
variable {n : ℕ} [NeZero n] [Etale (G.torsion n).hom] [Etale (G.torsion 3).hom]

theorem geometricBasis_exists_prescribed_three_alignment (hn : 2 ≤ n) (hthree : 3 ∣ n)
    (P Q P3 Q3 : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
    (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q)
    (hb3 : G.IsDrinfeldBasisOver 3 (𝟙 _) P3 Q3) :
    ∃ A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom,
      G.IsDrinfeldBasisOver n (𝟙 _) A B ∧
      G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (n/3) A = P3 ∧
      G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (n/3) B = Q3 := by
  let P0 := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (n/3) P
  let Q0 := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (n/3) Q
  have hb0 : G.IsDrinfeldBasisOver 3 (𝟙 _) P0 Q0 := hb.lower G hn hthree
  have ht := hb0.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  obtain ⟨C,hC⟩ := G.geometricBasis_exists_integral_three_alignment P0 Q0 P3 Q3 hb0 hb3
  let D := Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n)) C
  refine ⟨G.matrixFirstSection (𝟙 _) P Q D.val,
    G.matrixSecondSection (𝟙 _) P Q D.val,hb.matrix G hn D,?_,?_⟩
  · change G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (n/3)
      (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (C.val 0 0 : ZMod n).val (C.val 1 0 : ZMod n).val) = P3
    rw [G.integralColumn_lower_readback (𝟙 _) hthree P Q (n/3) ht.1 ht.2]
    exact hC.1
  · change G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (n/3)
      (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q
        (C.val 0 1 : ZMod n).val (C.val 1 1 : ZMod n).val) = Q3
    rw [G.integralColumn_lower_readback (𝟙 _) hthree P Q (n/3) ht.1 ht.2]
    exact hC.2

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_exists_prescribed_three_alignment
