import RequestProject.Vasiu.PeriodNativeIntegralMatrixCovariance

/-! Actual simultaneous integral descent of ALL ordered finite markings.
A single produced native curve isomorphism works for every level. The negative
determinant branch is corrected by an actual central negation isomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer WeierstrassCubic
local instance periodNativeSimultaneousElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem integralReduction_neg_one (N : ℕ) :
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) (-1 : IntegralMatrixGL2) = -1 := by
  apply Units.ext
  ext i j
  simp [Matrix.GeneralLinearGroup.map,Matrix.one_apply]

 theorem exists_periodNativeNegationIso (J : HodgeDomain) :
    ∃ e : projectiveScheme (model J) ≅ projectiveScheme (model J),
      e.hom ≫ structureMorphism (model J) = structureMorphism (model J) ∧
      yOriginSection (model J) ≫ e.hom = yOriginSection (model J) ∧
      ∀ (N : ℕ) (hN : 0 < N) (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (x : ZMod N×ZMod N),
        (affinePointToSection (model J) (periodLevelMatrixPoint J N hN B x)).val ≫ e.hom =
        (affinePointToSection (model J) (periodLevelMatrixPoint J N hN (-B) x)).val := by
  have hr : integralMatrixToReals (-1) = -1 := by
    apply Units.ext
    ext i j
    simp [integralMatrixToReals,Matrix.GeneralLinearGroup.map,Matrix.one_apply]
  have hJ : rationalConjugateHodgePoint (integralMatrixPoint (-1)) J = J := by
    apply Subtype.ext
    change (rationalToRealGL2 (integralMatrixPoint (-1)) : RealGL2)*J.val*
      (rationalToRealGL2 (integralMatrixPoint (-1)))⁻¹ = J.val
    rw [rationalToRealGL2_integralMatrixPoint,hr]
    simp
  have ha : integralAdjugate (-1) = -1 := by
    apply Units.ext
    ext i j
    change ((-1 : Matrix (Fin 2) (Fin 2) ℤ).adjugate i j) = (-1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two,Matrix.one_apply]
  have hh := exists_integralPeriodNativeIso_matrix (-1) J
  dsimp only at hh
  rw [hJ] at hh
  obtain ⟨e,he,ho,hpoint⟩ := hh
  refine ⟨e,he,ho,?_⟩
  intro N hN B x
  have h := hpoint N hN B x
  simpa only [ha,integralReduction_neg_one,neg_one_mul] using! h

 theorem exists_simultaneousIntegralPeriodNativeIso (z : IntegralMatrixGL2) (J : HodgeDomain) :
    let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
    ∃ e : projectiveScheme (model K) ≅ projectiveScheme (model J),
      e.hom ≫ structureMorphism (model J) = structureMorphism (model K) ∧
      yOriginSection (model K) ≫ e.hom = yOriginSection (model J) ∧
      ∀ (N : ℕ) (hN : 0 < N) (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (x : ZMod N×ZMod N),
        (affinePointToSection (model K) (periodLevelMatrixPoint K N hN
          ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) z)*B) x)).val ≫ e.hom =
        (affinePointToSection (model J) (periodLevelMatrixPoint J N hN B x)).val := by
  obtain ⟨e,he,ho,hpoint⟩ := exists_integralPeriodNativeIso_matrix z J
  have hu : IsUnit z.val.det := (Matrix.GeneralLinearGroup.det z).isUnit
  rcases Int.isUnit_iff.mp hu with hp | hn
  · have hz : integralAdjugate z*z=1 := by
      apply Units.ext
      change z.val.adjugate*z.val=1
      rw [Matrix.adjugate_mul,hp,one_smul]
    refine ⟨e,he,ho,?_⟩
    intro N hN B x
    have h := hpoint N hN ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) z)*B) x
    simpa only [← mul_assoc,← map_mul,hz,map_one,one_mul] using! h
  · have hz : integralAdjugate z*z= -1 := by
      apply Units.ext
      change z.val.adjugate*z.val= -1
      rw [Matrix.adjugate_mul,hn,neg_one_smul]
    obtain ⟨n,hne,hno,hnpoint⟩ := exists_periodNativeNegationIso J
    refine ⟨e ≪≫ n,?_,?_,?_⟩
    · simpa only [Iso.trans_hom,Category.assoc,hne] using! he
    · simpa only [Iso.trans_hom,← Category.assoc,ho] using! hno
    · intro N hN B x
      have h := hpoint N hN ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) z)*B) x
      simp only [← mul_assoc,← map_mul,hz,integralReduction_neg_one,neg_one_mul] at h
      rw [Iso.trans_hom,← Category.assoc,h]
      simpa only [neg_neg] using! hnpoint N hN (-B) x

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_simultaneousIntegralPeriodNativeIso
