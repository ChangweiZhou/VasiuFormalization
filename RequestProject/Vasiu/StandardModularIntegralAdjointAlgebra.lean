import RequestProject.Vasiu.StandardModularIntegralDeckInvolution

/-!
# The actual integral deck-invariant algebra

These declarations are extracted unchanged from
StandardModularIntegralAdjointQuotient so the actual generic-base-change
proof can use the integral algebra without importing the unrelated complete
production index. The names, definitions, and maps are preserved. This is
the repository's explicit order-two fixed coordinate algebra. Va3 §3.4.5
supplies the motivating finite-quotient construction; the explicit deck
formulas are part of the concrete model, not a statement of that paragraph.
-/

noncomputable section
namespace VasiuICM
namespace StandardModularIntegralAdjointQuotient
open StandardModularIntegralLevelThree
open StandardModularIntegralDeckInvolution
variable (R : Type) [CommRing R]

/-- The integral deck involution as an `R`-algebra homomorphism. -/
def sigmaAlg : CoordinateRing R →ₐ[R] CoordinateRing R where
  toRingHom := sigmaRingHom R
  commutes' := by
    intro r
    have h1 : algebraMap R (CoordinateRing R) r =
        algebraMap (AffineRing R) (CoordinateRing R) (algebraMap R (AffineRing R) r) :=
      IsScalarTower.algebraMap_apply R (AffineRing R) (CoordinateRing R) r
    have h2 : sigmaAffine R (algebraMap R (AffineRing R) r) = algebraMap R (AffineRing R) r := by
      show sigmaAffine R (Ideal.Quotient.mk (levelIdeal R) (MvPolynomial.C r)) = _
      rw [sigmaAffine_mk]
      have hC : sigmaPoly R (MvPolynomial.C r) = MvPolynomial.C r := by
        rw [← MvPolynomial.algebraMap_eq]
        exact (sigmaPoly R).commutes r
      rw [hC]
      rfl
    show sigmaRingHom R (algebraMap R (CoordinateRing R) r) = _
    rw [h1, sigmaRingHom_algebraMap]
    show algebraMap (AffineRing R) (CoordinateRing R) (sigmaAffine R _) = _
    rw [h2, ← h1]

@[simp] theorem sigmaAlg_apply (x : CoordinateRing R) : sigmaAlg R x = sigmaRingHom R x := rfl

/-- **The adjoint coordinate ring over `R`**: the invariants of the integral
deck involution. -/
def adjointSubalgebra : Subalgebra R (CoordinateRing R) :=
  AlgHom.equalizer (sigmaAlg R) (AlgHom.id R (CoordinateRing R))

theorem mem_adjointSubalgebra_iff (x : CoordinateRing R) :
    x ∈ adjointSubalgebra R ↔ sigmaRingHom R x = x :=
  AlgHom.mem_equalizer _ _ x

end StandardModularIntegralAdjointQuotient
end VasiuICM
