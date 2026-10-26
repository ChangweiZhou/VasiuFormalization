import RequestProject.Vasiu.PrincipalAugmentationTaylorDifferential
import RequestProject.Vasiu.PrincipalAugmentationWeightedResidue

/-! Weighted coefficients of the SAME original differential are literal
coefficients of its Taylor differential. No differential frame is selected. -/
noncomputable section
namespace VasiuICM
variable {K C : Type*} [CommRing K] [CommRing C] [Algebra K C]
    (σ : C →ₐ[K] K) {t : C} (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

theorem weightedJetResidue_eq_taylorDifferential
    (n : ℕ) (c : C) (w : Ω[C⁄K]) :
    letI : Algebra C (PowerSeries K) :=
      (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
    principalAugmentationWeightedJetResidue σ ht hI n
      (principalAugmentationTaylorDifferential σ ht hI w)
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c) =
        PowerSeries.coeff n (principalAugmentationTaylorDifferential σ ht hI (c • w)) := by
  letI : Algebra C (PowerSeries K) :=
    (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
  rw [principalAugmentationWeightedJetResidue_mk, map_smul]
  rfl

end VasiuICM
#print axioms VasiuICM.weightedJetResidue_eq_taylorDifferential
