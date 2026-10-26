import RequestProject.Vasiu.PrincipalAugmentationTaylorDifferentialHeterogeneous
import RequestProject.Vasiu.PrincipalAugmentationWeightedResidue

/-! The literal weighted quotient residue commutes with the heterogeneous
coefficient/germ square, for every original form and represented numerator. -/
noncomputable section
namespace VasiuICM

theorem principalAugmentationWeightedJetResidue_heterogeneous_mk
    {B K C S : Type*} [CommRing B] [CommRing K] [CommRing C] [CommRing S]
    [Algebra B K] [Algebra B C] [Algebra K S] [Algebra C S] [Algebra B S]
    [IsScalarTower B K S] [IsScalarTower B C S] [SMulCommClass K C S]
    (β : B ≃+* K) (hβ : ∀ b : B, algebraMap B K b = β b)
    (σ : C →ₐ[B] B) (τ : S →ₐ[K] K)
    (haug : ∀ c : C, β (σ c) = τ (algebraMap C S c))
    {t : C} (ht : t ∈ nonZeroDivisors C)
    (htS : algebraMap C S t ∈ nonZeroDivisors S)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {algebraMap C S t})
    (n : ℕ) :
    letI : Algebra C (PowerSeries B) :=
      (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
    letI : Algebra S (PowerSeries K) :=
      (principalAugmentationTaylor τ htS hJ).toRingHom.toAlgebra
    ∀ (w : Ω[C⁄B]) (c : C),
      β (principalAugmentationWeightedJetResidue σ ht hI n
        (principalAugmentationTaylorDifferential σ ht hI w)
        (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom)^(n+1)) c)) =
      principalAugmentationWeightedJetResidue τ htS hJ n
        (principalAugmentationTaylorDifferential τ htS hJ
          (KaehlerDifferential.map B K C S w))
        (Ideal.Quotient.mk ((RingHom.ker τ.toRingHom)^(n+1)) (algebraMap C S c)) := by
  letI : Algebra C (PowerSeries B) :=
    (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
  letI : Algebra S (PowerSeries K) :=
    (principalAugmentationTaylor τ htS hJ).toRingHom.toAlgebra
  intro w c
  rw [principalAugmentationWeightedJetResidue_mk, principalAugmentationWeightedJetResidue_mk]
  change β.toRingHom (PowerSeries.coeff n
    (principalAugmentationTaylor σ ht hI c *
      principalAugmentationTaylorDifferential σ ht hI w)) = _
  rw [← PowerSeries.coeff_map, map_mul,
    principalAugmentationTaylor_heterogeneous β hβ σ τ haug ht htS hI hJ,
    principalAugmentationTaylorDifferential_heterogeneous β hβ σ τ haug ht htS hI hJ]

end VasiuICM
#print axioms VasiuICM.principalAugmentationWeightedJetResidue_heterogeneous_mk

