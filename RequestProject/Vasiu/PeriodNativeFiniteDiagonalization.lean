import RequestProject.Vasiu.IntegralSpecialLinearRightDiagonalLift
import RequestProject.Vasiu.PeriodNativeSimultaneousIntegralCovariance
import RequestProject.Vasiu.PeriodDiagonalUnitMarking

/-! Any actual high-level period marking is reduced GEOMETRICALLY to a
unit-scaled first generator and unchanged second on a produced integral Hodge
translate. The original native curve isomorphism, base/origin, and all high
labels are retained; this does not yet assert cyclic quotient compatibility. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer WeierstrassCubic IntegralMatrixReduction
local instance periodNativeFiniteDiagonalizationElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem exists_periodNativeFiniteDiagonalization (J : HodgeDomain)
    (N : ℕ) (hN : 0 < N) (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    ∃ E : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      let z := Matrix.SpecialLinearGroup.toGL E
      let K := rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) J
      ∃ e : projectiveScheme (model J) ≅ projectiveScheme (model K),
        Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) z *
          diagonalUnit (Matrix.GeneralLinearGroup.det A) = A ∧
        e.hom ≫ structureMorphism (model K) = structureMorphism (model J) ∧
        yOriginSection (model J) ≫ e.hom = yOriginSection (model K) ∧
        ∀ x : ZMod N×ZMod N,
          (affinePointToSection (model J) (periodLevelMatrixPoint J N hN A x)).val ≫ e.hom =
          (affinePointToSection (model K) (periodLevelMatrixPoint K N hN
            (diagonalUnit (Matrix.GeneralLinearGroup.det A)) x)).val := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨E,hE⟩ := exists_integralSpecialLinear_rightDiagonal N A
  let z := Matrix.SpecialLinearGroup.toGL E
  let K := rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) J
  have hK : rationalConjugateHodgePoint (integralMatrixPoint z) K = J := by
    apply Subtype.ext
    simp [K,rationalConjugateHodgePoint,integralMatrixPoint,map_inv,mul_assoc]
  have hh := exists_simultaneousIntegralPeriodNativeIso z K
  dsimp only at hh
  rw [hK] at hh
  obtain ⟨e,he,ho,hpoint⟩ := hh
  refine ⟨E,e,hE,he,ho,?_⟩
  intro x
  have hx := hpoint N hN (diagonalUnit (Matrix.GeneralLinearGroup.det A)) x
  dsimp only [z] at hx
  simpa only [hE] using! hx

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_periodNativeFiniteDiagonalization
