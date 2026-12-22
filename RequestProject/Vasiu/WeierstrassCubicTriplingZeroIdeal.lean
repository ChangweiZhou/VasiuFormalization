import RequestProject.Vasiu.WeierstrassCubicTriplingAffineFormula
import RequestProject.Vasiu.WeierstrassCubicTriplingCoprime

/-! # Both target-zero coordinates give the actual affine division ideal

On the source affine cubic with Omega inverted, the target Y-chart coordinates
are N*psi/Omega and psi^3/Omega. Their ideal is (psi), by the checked integral
Bezout certificate. This is an algebraic ingredient of the underlying scheme
zero fibre; no group structure or group kernel is asserted.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

/-- The source affine ring on the preimage of the target Y-chart. -/
abbrev TriplingZeroAffineDomain := Localization.Away (affineTriplingOmega a1 a3)

def zeroAffineMap : AffineCoordinateRing (curve a1 a3) →+* TriplingZeroAffineDomain a1 a3 :=
  algebraMap _ _

def inverseOmega : TriplingZeroAffineDomain a1 a3 :=
  IsLocalization.Away.invSelf (S := TriplingZeroAffineDomain a1 a3)
    (affineTriplingOmega a1 a3)

theorem omega_mul_inverseOmega :
    zeroAffineMap a1 a3 (affineTriplingOmega a1 a3) * inverseOmega a1 a3 = 1 :=
  IsLocalization.Away.mul_invSelf (S := TriplingZeroAffineDomain a1 a3)
    (affineTriplingOmega a1 a3)

private theorem inverseOmega_isUnit : IsUnit (inverseOmega a1 a3) := by
  exact ⟨⟨inverseOmega a1 a3, zeroAffineMap a1 a3 (affineTriplingOmega a1 a3),
    by rw [mul_comm]; exact omega_mul_inverseOmega a1 a3,
    omega_mul_inverseOmega a1 a3⟩, rfl⟩

/-- The first target-zero coordinate, in the genuine Omega localization. -/
def zeroAffineU : TriplingZeroAffineDomain a1 a3 :=
  zeroAffineMap a1 a3 (affineTriplingN a1 a3 * affineTriplingPsi a1 a3) *
    inverseOmega a1 a3

/-- The second target-zero coordinate; both generators are retained. -/
def zeroAffineV : TriplingZeroAffineDomain a1 a3 :=
  zeroAffineMap a1 a3 (affineTriplingPsi a1 a3 ^ 3) * inverseOmega a1 a3

private theorem span_mul_cube_eq (S : Type*) [CommRing S] (p n : S)
    (h : IsCoprime n p) :
    (Ideal.span {n * p, p ^ 3} : Ideal S) = Ideal.span {p} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact Ideal.mem_span_singleton.mpr ⟨n, by ring⟩
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact Ideal.mem_span_singleton.mpr ⟨p ^ 2, by ring⟩
  · rw [Ideal.span_le]
    intro x hx
    have hx' : x = p := Set.mem_singleton_iff.mp hx
    subst x
    have hc : IsCoprime n (p ^ 2) := h.pow_right
    obtain ⟨s, t, hst⟩ := hc
    apply Ideal.mem_span_pair.mpr
    refine ⟨s, t, ?_⟩
    linear_combination p * hst

/-- The actual division polynomial and numerator are coprime in the affine ring. -/
theorem affineTriplingPsi_N_isCoprime
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    IsCoprime (affineTriplingPsi a1 a3) (affineTriplingN a1 a3) := by
  apply tripling_psi3_npoly_isCoprime
  simpa only [map_mul, map_pow, map_sub, map_ofNat] using!
    hΔ.map (algebraMap A (AffineCoordinateRing (curve a1 a3)))

/-- The two actual target-zero coordinates cut out psi, including its scheme structure. -/
theorem zeroAffineIdeal_eq_psi
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    (Ideal.span {zeroAffineU a1 a3, zeroAffineV a1 a3} :
      Ideal (TriplingZeroAffineDomain a1 a3)) =
        Ideal.span {zeroAffineMap a1 a3 (affineTriplingPsi a1 a3)} := by
  unfold zeroAffineU zeroAffineV
  rw [Ideal.span_insert,
    Ideal.span_singleton_mul_right_unit (inverseOmega_isUnit a1 a3),
    Ideal.span_singleton_mul_right_unit (inverseOmega_isUnit a1 a3),
    ← Ideal.span_insert, map_mul, map_pow]
  exact span_mul_cube_eq _ _ _
    (((affineTriplingPsi_N_isCoprime a1 a3 hΔ).map (zeroAffineMap a1 a3)).symm)

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroAffineIdeal_eq_psi
