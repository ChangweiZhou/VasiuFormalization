import RequestProject.Vasiu.ResidueExtensionStage

/-! The localized polynomial realization has its original residue-field map,
not merely an abstract ring isomorphism. -/
noncomputable section
universe u v
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {L : Type v} [Field L] [Algebra R L]
  [Algebra (IsLocalRing.ResidueField R) L]
  [IsScalarTower R (IsLocalRing.ResidueField R) L]
variable {n : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] L) (hf : Function.Surjective f)

local instance residueExtension_readback_kernel_prime :
    (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime f.toRingHom

theorem residueExtensionStage_residueEquiv_polynomial (p : MvPolynomial (Fin n) R) :
    residueExtensionStage_residueEquiv f hf
      (IsLocalRing.residue (residueExtensionStage f)
        (algebraMap (MvPolynomial (Fin n) R) (residueExtensionStage f) p)) = f p := by
  letI : (RingHom.ker f.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f.toRingHom hf
  have h := IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk
    (RingHom.ker f.toRingHom) (residueExtensionStage f) p
  change (RingHom.quotientKerEquivOfSurjective hf)
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal
      (RingHom.ker f.toRingHom) (residueExtensionStage f)).symm
      (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin n) R)
        (residueExtensionStage f) p))) = f p
  rw [← h, AlgEquiv.symm_apply_apply]
  rfl

theorem residueExtensionStage_residueEquiv_scalar (r : R) :
    residueExtensionStage_residueEquiv f hf
      (IsLocalRing.residue (residueExtensionStage f)
        (algebraMap R (residueExtensionStage f) r)) = algebraMap R L r := by
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R)
    (residueExtensionStage f)]
  rw [residueExtensionStage_residueEquiv_polynomial, f.commutes]
end VasiuICM

#print axioms VasiuICM.residueExtensionStage_residueEquiv_polynomial
#print axioms VasiuICM.residueExtensionStage_residueEquiv_scalar
