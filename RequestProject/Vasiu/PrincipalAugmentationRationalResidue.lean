import RequestProject.Vasiu.PrincipalAugmentationFractionTaylor
import RequestProject.Vasiu.PrincipalAugmentationWeightedResidue
import RequestProject.Vasiu.PrincipalAugmentationTaylorNaturality

/-! # Existing jet residues are residues of actual rational germs

This comparison keeps the original augmentation quotient, Taylor map, and
formal invariant-differential factor. It is the interface for applying a
future global meromorphic residue theorem to the original sheaf principal
parts. No global reciprocity or residue-zero lifting is assumed or proved.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C : Type*} [Field B] [CommRing C] [IsDomain C] [Algebra B C]
  [IsNoetherianRing C] [IsLocalRing C]
  (σ : C →ₐ[B] B) {t : C}
  (ht : t ∈ nonZeroDivisors C)
  (hI : RingHom.ker σ.toRingHom = Ideal.span {t})

/-- The existing actual jet functional is the coefficient residue of the
fraction-field image of x/t^(n+1), weighted by the original differential. -/
theorem principalAugmentationWeightedJetResidue_eq_rational_residue
    (n : ℕ) (g : PowerSeries B) (x : C) :
    principalAugmentationWeightedJetResidue σ ht hI n g
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x) =
      formalDifferentialResidue
        (principalAugmentationFractionTaylor σ ht hI
          (algebraMap C (FractionRing C) x /
            algebraMap C (FractionRing C) t ^ (n + 1)) *
          HahnSeries.ofPowerSeries ℤ B g) := by
  rw [principalAugmentationFractionTaylor_parameter_pole, mul_assoc,
    ← map_mul, principalAugmentationWeightedJetResidue_mk_eq_laurent]

section OriginalChart

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
  [Algebra B R] [Algebra B S] [IsNoetherianRing S] [IsLocalRing S]

/-- The original affine jet residue uses the fraction field of the actual
stalk, via the same augmentation-preserving germ map and same parameter.
The affine source is not required to be a domain or a local ring. -/
theorem principalAugmentationWeightedJetResidue_eq_stalk_rational_residue
    (σ₀ : R →ₐ[B] B) (τ : S →ₐ[B] B) (φ : R →ₐ[B] S)
    (hφ : ∀ x : R, τ (φ x) = σ₀ x) {u : R}
    (hu : u ∈ nonZeroDivisors R) (hφu : φ u ∈ nonZeroDivisors S)
    (hR : RingHom.ker σ₀.toRingHom = Ideal.span {u})
    (hS : RingHom.ker τ.toRingHom = Ideal.span {φ u})
    (n : ℕ) (g : PowerSeries B) (x : R) :
    principalAugmentationWeightedJetResidue σ₀ hu hR n g
      (Ideal.Quotient.mk ((RingHom.ker σ₀.toRingHom) ^ (n + 1)) x) =
      formalDifferentialResidue
        (principalAugmentationFractionTaylor τ hφu hS
          (algebraMap S (FractionRing S) (φ x) /
            algebraMap S (FractionRing S) (φ u) ^ (n + 1)) *
          HahnSeries.ofPowerSeries ℤ B g) := by
  rw [principalAugmentationFractionTaylor_parameter_pole, mul_assoc,
    ← map_mul, principalAugmentationTaylor_naturality σ₀ τ φ hφ hu hφu hR hS x,
    principalAugmentationWeightedJetResidue_mk_eq_laurent]

end OriginalChart

end VasiuICM

#print axioms VasiuICM.principalAugmentationWeightedJetResidue_eq_rational_residue
#print axioms VasiuICM.principalAugmentationWeightedJetResidue_eq_stalk_rational_residue
