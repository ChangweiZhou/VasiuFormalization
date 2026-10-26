import RequestProject.Vasiu.EtalePolynomialDifferentialInjection

/-! Normalization of the constructed étale-polynomial differential frame:
its coefficient of the literal pulled-back dx is one. -/
noncomputable section
universe u v
open scoped TensorProduct
namespace VasiuICM
variable (K : Type u) (B : Type v)
  [CommRing K] [CommRing B] [Algebra K B] [Algebra (Polynomial K) B]
  [IsScalarTower K (Polynomial K) B] [Algebra.FormallyEtale (Polynomial K) B]

theorem etalePolynomialDifferentialEquiv_map (ω : Ω[Polynomial K⁄K]) :
    etalePolynomialDifferentialEquiv K B
      (KaehlerDifferential.map K K (Polynomial K) B ω) =
    algebraMap (Polynomial K) B (KaehlerDifferential.polynomialEquiv K ω) := by
  have h : (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Polynomial K) B).symm
      (KaehlerDifferential.map K K (Polynomial K) B ω) = 1 ⊗ₜ[Polynomial K] ω := by
    apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Polynomial K) B).symm_apply_eq.mpr
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul]
  simp only [etalePolynomialDifferentialEquiv, LinearEquiv.trans_apply, h,
    LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
    Algebra.smul_def, mul_one]

theorem etalePolynomialDifferentialEquiv_D_X :
    etalePolynomialDifferentialEquiv K B
      (KaehlerDifferential.D K B (algebraMap (Polynomial K) B Polynomial.X)) = 1 := by
  rw [← KaehlerDifferential.map_D K K (Polynomial K) B,
    etalePolynomialDifferentialEquiv_map, KaehlerDifferential.polynomialEquiv_D,
    Polynomial.derivative_X, map_one]

end VasiuICM
#print axioms VasiuICM.etalePolynomialDifferentialEquiv_map
#print axioms VasiuICM.etalePolynomialDifferentialEquiv_D_X
