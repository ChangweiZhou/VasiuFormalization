import RequestProject.Vasiu.AwayPrincipalLevelIntegralMatrix
import RequestProject.Vasiu.AwayIntegralGeneralLinearResidueSurjective

/-! The ORIGINAL represented K^p(i) surjects onto the actual finite reduction
kernel at j when i|j and both levels are prime to p. The preimage is constructed
by direct integral GL2 lifting, not by presumed coherent-evaluation surjectivity. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime) (i j : ℕ) (hi : i ≠ 0) (hj : j ≠ 0)
  (hip : Nat.Coprime i p) (hjp : Nat.Coprime j p) (hij : i ∣ j)

def awayPrincipalLevelFiniteKernelResidue :
    generalLinearTwoAwayFromPPrincipalLevel p hp i →* drinfeldReductionKernel hij where
  toFun g := ⟨awayIntegralMatrixResidue p hp j hj hjp
      (awayPrincipalLevelIntegralMatrixHom p hp i g),by
    change Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i))
      (awayIntegralMatrixResidue p hp j hj hjp
        (awayPrincipalLevelIntegralMatrixHom p hp i g)) = 1
    rw [awayIntegralMatrixResidue_reduce p hp i j hi hj hip hjp hij]
    exact (awayIntegralMatrixResidue_eq_one_iff p hp i hi hip _).mpr
      (awayPrincipalLevelIntegralMatrixHom_congruent p hp i g)⟩
  map_one' := by
    apply Subtype.ext
    exact map_one ((awayIntegralMatrixResidue p hp j hj hjp).comp
      (awayPrincipalLevelIntegralMatrixHom p hp i))
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul ((awayIntegralMatrixResidue p hp j hj hjp).comp
      (awayPrincipalLevelIntegralMatrixHom p hp i)) g h

theorem awayPrincipalLevelFiniteKernelResidue_surjective :
    Function.Surjective (awayPrincipalLevelFiniteKernelResidue p hp i j hi hj hip hjp hij) := by
  intro C
  obtain ⟨M,hM⟩ := awayIntegralGeneralLinearResidue_surjective p hp j hj hjp C.val
  let gI := awayIntegralMatrixImage p hp M
  have hres : awayIntegralMatrixResidue p hp j hj hjp gI = C.val := by
    rw [awayIntegralMatrixResidue_image]
    exact hM
  have hresI : awayIntegralMatrixResidue p hp i hi hip gI = 1 := by
    rw [← awayIntegralMatrixResidue_reduce p hp i j hi hj hip hjp hij,hres]
    exact C.property
  have hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp i gI.val :=
    (awayIntegralMatrixResidue_eq_one_iff p hp i hi hip gI).mp hresI
  refine ⟨awayIntegralMatrixPrincipalLevelPoint p hp i gI hg,?_⟩
  apply Subtype.ext
  change awayIntegralMatrixResidue p hp j hj hjp
    (awayPrincipalLevelIntegralMatrixHom p hp i
      (awayIntegralMatrixPrincipalLevelPoint p hp i gI hg)) = C.val
  rw [awayIntegralMatrixPrincipalLevelPoint_matrix]
  exact hres

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevelFiniteKernelResidue
#print axioms VasiuICM.awayPrincipalLevelFiniteKernelResidue_surjective
