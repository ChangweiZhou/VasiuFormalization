import RequestProject.Vasiu.PeriodNativeIntegralCovariance
import RequestProject.Vasiu.PeriodArbitraryMatrixMultiplication
import RequestProject.Vasiu.StandardModularPeriodClassifierEquivariance

/-! The produced integral-period scheme isomorphism reads every arbitrary
finite matrix basis, with the exact adjugate matrix on the LEFT. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer WeierstrassCubic
local instance periodNativeIntegralMatrixElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem periodLevelMatrixPoint_integral (J : HodgeDomain) (N : ℕ) (hN : 0 < N)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (a b : ℤ) :
    periodLevelMatrixPoint J N hN (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) g)
      ((a:ZMod N),(b:ZMod N)) =
      periodLevelPoint J N (g 0 0*a+g 0 1*b) (g 1 0*a+g 1 1*b) := by
  change (periodLevelTorsionEquiv J N hN (periodLevelBasisChange N _ _)).val = _
  rw [periodLevelBasisChange_apply]
  have h : (((g 0 0*a+g 0 1*b:ℤ):ZMod N),((g 1 0*a+g 1 1*b:ℤ):ZMod N)) =
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) g) 0 0*(a:ZMod N)+
        (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) g) 0 1*(b:ZMod N),
       (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) g) 1 0*(a:ZMod N)+
        (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) g) 1 1*(b:ZMod N)) := by simp
  rw [← h]
  exact periodLevelTorsionMap_intCast J N hN _ _

 theorem periodLevelMatrixPoint_adjugate (J : HodgeDomain) (N : ℕ) (hN : 0 < N)
    (z : IntegralMatrixGL2) (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (x : ZMod N×ZMod N) :
    periodLevelMatrixPoint J N hN
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) (integralAdjugate z))*B) x =
      periodLevelPoint J N
        (z 1 1*(periodLevelBasisChange N B x).1.val-z 0 1*(periodLevelBasisChange N B x).2.val)
        (z 0 0*(periodLevelBasisChange N B x).2.val-z 1 0*(periodLevelBasisChange N B x).1.val) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [periodLevelMatrixPoint_mul]
  have h := periodLevelMatrixPoint_integral J N hN (integralAdjugate z)
    (periodLevelBasisChange N B x).1.val (periodLevelBasisChange N B x).2.val
  simpa [integralAdjugate,Matrix.adjugate_fin_two,sub_eq_add_neg,mul_comm,add_comm] using! h

 theorem exists_integralPeriodNativeIso_matrix (z : IntegralMatrixGL2) (J : HodgeDomain) :
    let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
    ∃ e : projectiveScheme (model K) ≅ projectiveScheme (model J),
      e.hom ≫ structureMorphism (model J) = structureMorphism (model K) ∧
      yOriginSection (model K) ≫ e.hom = yOriginSection (model J) ∧
      ∀ (N : ℕ) (hN : 0 < N) (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (x : ZMod N×ZMod N),
        (affinePointToSection (model K) (periodLevelMatrixPoint K N hN B x)).val ≫ e.hom =
        (affinePointToSection (model J) (periodLevelMatrixPoint J N hN
          ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) (integralAdjugate z))*B) x)).val := by
  obtain ⟨e,he,ho,hpoint⟩ := exists_integralPeriodNativeIso z J
  refine ⟨e,he,ho,?_⟩
  intro N hN B x
  rw [periodLevelMatrixPoint_adjugate]
  exact hpoint N (periodLevelBasisChange N B x).1.val (periodLevelBasisChange N B x).2.val

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_integralPeriodNativeIso_matrix
