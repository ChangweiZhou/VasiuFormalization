import RequestProject.Vasiu.PolynomialGenericDifferentialInjection
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM

/-- A genuine étale polynomial algebra has the transported polynomial
differential basis. No frame premise is supplied. -/
def etalePolynomialDifferentialEquiv (K : Type u) (B : Type v)
    [CommRing K] [CommRing B] [Algebra K B] [Algebra (Polynomial K) B]
    [IsScalarTower K (Polynomial K) B] [Algebra.FormallyEtale (Polynomial K) B] :
    Ω[B⁄K] ≃ₗ[B] B :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Polynomial K) B).symm.trans
    ((LinearEquiv.baseChange (Polynomial K) B Ω[Polynomial K⁄K] (Polynomial K)
      (KaehlerDifferential.polynomialEquiv K)).trans
      (TensorProduct.AlgebraTensorModule.rid (Polynomial K) B B))

/-- Native generic restriction is injective for a domain étale over the
polynomial chart, via the constructed differential basis and localization. -/
theorem etalePolynomial_genericDifferential_injective
    (K : Type u) (B : Type v) (F : Type w)
    [Field K] [CommRing B] [IsDomain B] [Field F]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Algebra.FormallyEtale (Polynomial K) B]
    [Algebra B F] [IsFractionRing B F] [Algebra K F] [IsScalarTower K B F] :
    Function.Injective (KaehlerDifferential.map K K B F) := by
  let f := KaehlerDifferential.map K K B F
  letI : IsLocalizedModule (nonZeroDivisors B) f :=
    KaehlerDifferential.isLocalizedModule_map K B F (nonZeroDivisors B)
  intro ω η h
  obtain ⟨c,hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors B) (f := f) h
  change (c : B) • ω = (c : B) • η at hc
  apply (etalePolynomialDifferentialEquiv K B).injective
  have hp := congrArg (etalePolynomialDifferentialEquiv K B) hc
  rw [map_smul,map_smul] at hp
  exact mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp c.property) hp

end VasiuICM
#print axioms VasiuICM.etalePolynomialDifferentialEquiv
#print axioms VasiuICM.etalePolynomial_genericDifferential_injective
