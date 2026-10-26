import RequestProject.Vasiu.PrincipalAugmentationTaylorNaturality
import RequestProject.Vasiu.PrincipalAugmentationWeightedResidue

/-! Change the coefficient ring by a literal ring equivalence while retaining
the SAME ring C and regular parameter t. Compatibility is explicit here;
the later geometric consumer must derive it from actual structural maps. -/
noncomputable section
namespace VasiuICM

variable {B K C : Type*} [CommRing B] [CommRing K] [CommRing C]
    [Algebra B C] [Algebra K C]
    (β : B ≃+* K)
    (hbase : ∀ b : B, algebraMap K C (β b) = algebraMap B C b)
    (σ : C →ₐ[B] B) (τ : C →ₐ[K] K)
    (haug : ∀ x : C, β (σ x) = τ x)
    {t : C} (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {t})

include hbase haug in
theorem principalAugmentationDividedRemainder_baseEquiv (x : C) :
    principalAugmentationDividedRemainder σ ht hI x =
      principalAugmentationDividedRemainder τ ht hJ x := by
  apply regularParameter_mul_left_cancel ht
  apply add_left_cancel (a := algebraMap B C (σ x))
  have hτ := principalAugmentationDividedRemainder_spec τ ht hJ x
  rw [← haug x, hbase] at hτ
  exact (principalAugmentationDividedRemainder_spec σ ht hI x).trans hτ.symm

include hbase haug in
theorem principalAugmentationTaylorCoefficient_baseEquiv (n : ℕ) (x : C) :
    β (principalAugmentationTaylorCoefficient σ ht hI n x) =
      principalAugmentationTaylorCoefficient τ ht hJ n x := by
  induction n generalizing x with
  | zero => exact haug x
  | succ n ih =>
      rw [principalAugmentationTaylorCoefficient_succ,
        principalAugmentationTaylorCoefficient_succ,
        principalAugmentationDividedRemainder_baseEquiv β hbase σ τ haug ht hI hJ]
      exact ih _

include hbase haug in
theorem principalAugmentationTaylor_baseEquiv (x : C) :
    PowerSeries.map β.toRingHom (principalAugmentationTaylor σ ht hI x) =
      principalAugmentationTaylor τ ht hJ x := by
  ext n
  rw [PowerSeries.coeff_map, principalAugmentationTaylor_coeff,
    principalAugmentationTaylor_coeff]
  exact principalAugmentationTaylorCoefficient_baseEquiv β hbase σ τ haug ht hI hJ n x

include hbase haug in
theorem principalAugmentationWeightedJetResidue_baseEquiv_mk
    (n : ℕ) (g : PowerSeries B) (x : C) :
    β (principalAugmentationWeightedJetResidue σ ht hI n g
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n+1)) x)) =
    principalAugmentationWeightedJetResidue τ ht hJ n (PowerSeries.map β.toRingHom g)
      (Ideal.Quotient.mk ((RingHom.ker τ.toRingHom) ^ (n+1)) x) := by
  rw [principalAugmentationWeightedJetResidue_mk,
    principalAugmentationWeightedJetResidue_mk]
  change β.toRingHom (PowerSeries.coeff n (principalAugmentationTaylor σ ht hI x * g)) = _
  rw [← PowerSeries.coeff_map, map_mul,
    principalAugmentationTaylor_baseEquiv β hbase σ τ haug ht hI hJ]

end VasiuICM
#print axioms VasiuICM.principalAugmentationDividedRemainder_baseEquiv
#print axioms VasiuICM.principalAugmentationTaylor_baseEquiv
#print axioms VasiuICM.principalAugmentationWeightedJetResidue_baseEquiv_mk
