import RequestProject.Vasiu.PolynomialDifferentialTraceCoefficient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A base-linear functional respects actual principal-ideal congruence of
source coefficients. This is derived from linearity, not an assumption about
the functional. Applied below to the REAL differential trace coefficient. -/
noncomputable section
universe v
namespace VasiuICM

theorem principalCoefficient_linearMap_quotient_congr
    {P B M : Type*} [CommRing P] [CommRing B] [Algebra P B]
    [AddCommGroup M] [Module B M] [Module P M] [IsScalarTower P B M]
    (L : M →ₗ[P] P) (p : P) (c d : B) (ω : M)
    (h : c-d ∈ Ideal.span {algebraMap P B p}) :
    Ideal.Quotient.mk (Ideal.span {p}) (L (c • ω)) =
      Ideal.Quotient.mk (Ideal.span {p}) (L (d • ω)) := by
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub, ← sub_smul]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h
  rw [ha, mul_smul, IsScalarTower.algebraMap_smul, map_smul, smul_eq_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right p (L (a • ω)))

namespace MatrixDifferentialTrace
open PolynomialJet
variable (K : Type*) {B : Type*} [CommRing K] [CommRing B]
  [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem polynomialCoefficient_differentialTrace_lowJet_congr
    (N : ℕ) (e : Module.Basis ι (Polynomial K) B)
    (c d : B) (ω : Ω[B⁄K])
    (h : Ideal.Quotient.mk
        ((xPowerIdeal K N).map (algebraMap (Polynomial K) B)) c =
      Ideal.Quotient.mk
        ((xPowerIdeal K N).map (algebraMap (Polynomial K) B)) d) :
    Ideal.Quotient.mk (xPowerIdeal K N)
        (KaehlerDifferential.polynomialEquiv K (differentialTrace K e (c • ω))) =
      Ideal.Quotient.mk (xPowerIdeal K N)
        (KaehlerDifferential.polynomialEquiv K (differentialTrace K e (d • ω))) := by
  let L : Ω[B⁄K] →ₗ[Polynomial K] Polynomial K :=
    (KaehlerDifferential.polynomialEquiv K).toLinearMap.comp (differentialTrace K e)
  have hm : c-d ∈ Ideal.span {algebraMap (Polynomial K) B (Polynomial.X ^ N)} := by
    have hh := Ideal.Quotient.eq.mp h
    simpa only [xPowerIdeal, Ideal.map_span, Set.image_singleton] using! hh
  exact principalCoefficient_linearMap_quotient_congr L (Polynomial.X ^ N) c d ω hm

theorem polynomialCoefficient_differentialTrace_replace_selectedLift
    (N : ℕ) (e : Module.Basis ι (Polynomial K) B)
    (lift c : B) (ω : Ω[B⁄K])
    (h : Ideal.Quotient.mk
        ((xPowerIdeal K N).map (algebraMap (Polynomial K) B)) c =
      Ideal.Quotient.mk
        ((xPowerIdeal K N).map (algebraMap (Polynomial K) B)) (lift*c)) :
    Ideal.Quotient.mk (xPowerIdeal K N)
        (KaehlerDifferential.polynomialEquiv K (differentialTrace K e (c • ω))) =
      Ideal.Quotient.mk (xPowerIdeal K N)
        (KaehlerDifferential.polynomialEquiv K
          (differentialTrace K e (lift • (c • ω)))) := by
  rw [smul_smul]
  exact polynomialCoefficient_differentialTrace_lowJet_congr K N e c (lift*c) ω h

end MatrixDifferentialTrace
end VasiuICM
#print axioms VasiuICM.principalCoefficient_linearMap_quotient_congr
#print axioms VasiuICM.MatrixDifferentialTrace.polynomialCoefficient_differentialTrace_lowJet_congr
#print axioms VasiuICM.MatrixDifferentialTrace.polynomialCoefficient_differentialTrace_replace_selectedLift

