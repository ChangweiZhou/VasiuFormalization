import RequestProject.Vasiu.WeierstrassCubicTriplingZeroIdeal

/-! # Removing the actual Omega localization from the affine zero fibre

Modulo psi, Omega is a unit by the checked numerator identity and Bezout
certificate. Explicit quotient/localization maps therefore identify the
actual two-coordinate zero quotient with the affine cubic modulo psi.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open MvPolynomial
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

private theorem dehomCubic_coord (i : Fin 3) :
    dehomCubic (curve a1 a3) (coord (curve a1 a3) i) =
      (![affineX (curve a1 a3), affineY (curve a1 a3), 1] :
        Fin 3 → AffineCoordinateRing (curve a1 a3)) i := by
  fin_cases i <;> simp [coord, dehomogenize, affineX, affineY]

private theorem dehomCubic_algebraMap (a : A) :
    dehomCubic (curve a1 a3) (algebraMap A (CoordinateRing (curve a1 a3)) a) =
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a := by
  rw [← quotientMap_C a1 a3 a, dehomCubic_quotientMap]
  simp only [dehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (affineIdeal (curve a1 a3))).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

private theorem affine_cubic_coordinates :
    affineY (curve a1 a3) ^ 2 +
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a1 *
        affineX (curve a1 a3) * affineY (curve a1 a3) +
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a3 *
        affineY (curve a1 a3) = affineX (curve a1 a3) ^ 3 := by
  have h := congrArg (dehomCubic (curve a1 a3)) (coordinate_cubic_relation a1 a3)
  simp only [(dehomCubic (curve a1 a3)).map_add, (dehomCubic (curve a1 a3)).map_mul,
    (dehomCubic (curve a1 a3)).map_pow, dehomCubic_coord, dehomCubic_algebraMap] at h
  change affineY (curve a1 a3) ^ 2 * 1 +
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a1 *
        affineX (curve a1 a3) * affineY (curve a1 a3) * 1 +
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a3 *
        affineY (curve a1 a3) * 1 ^ 2 = affineX (curve a1 a3) ^ 3 at h
  linear_combination h


theorem affineTriplingPsi_Omega_isCoprime
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    IsCoprime (affineTriplingPsi a1 a3) (affineTriplingOmega a1 a3) := by
  apply tripling_psi3_y_isCoprime_of_relation
  · simpa only [map_mul, map_pow, map_sub, map_ofNat] using!
      hΔ.map (algebraMap A (AffineCoordinateRing (curve a1 a3)))
  · exact affine_cubic_relation _ _ _ _ (affine_cubic_coordinates a1 a3)

def affineDivisionIdeal : Ideal (AffineCoordinateRing (curve a1 a3)) :=
  Ideal.span {affineTriplingPsi a1 a3}

abbrev AffineDivisionRing := AffineCoordinateRing (curve a1 a3) ⧸ affineDivisionIdeal a1 a3

def affineDivisionMap : AffineCoordinateRing (curve a1 a3) →+* AffineDivisionRing a1 a3 :=
  Ideal.Quotient.mk (affineDivisionIdeal a1 a3)

@[simp] theorem affineDivisionMap_psi :
    affineDivisionMap a1 a3 (affineTriplingPsi a1 a3) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Omega is already invertible on the actual division-polynomial quotient. -/
theorem affineDivisionMap_omega_isUnit
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    IsUnit (affineDivisionMap a1 a3 (affineTriplingOmega a1 a3)) := by
  have h := (affineTriplingPsi_Omega_isCoprime a1 a3 hΔ).map (affineDivisionMap a1 a3)
  rw [affineDivisionMap_psi, isCoprime_zero_left] at h
  exact h

def localizedDivisionIdeal : Ideal (TriplingZeroAffineDomain a1 a3) :=
  Ideal.span {zeroAffineMap a1 a3 (affineTriplingPsi a1 a3)}

abbrev LocalizedDivisionRing := TriplingZeroAffineDomain a1 a3 ⧸ localizedDivisionIdeal a1 a3

def localizedDivisionMap : TriplingZeroAffineDomain a1 a3 →+* LocalizedDivisionRing a1 a3 :=
  Ideal.Quotient.mk (localizedDivisionIdeal a1 a3)

@[simp] theorem localizedDivisionMap_psi :
    localizedDivisionMap a1 a3 (zeroAffineMap a1 a3 (affineTriplingPsi a1 a3)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))

def zeroLocalizationToDivision : TriplingZeroAffineDomain a1 a3 →+* AffineDivisionRing a1 a3 :=
  Localization.awayLift (affineDivisionMap a1 a3) (affineTriplingOmega a1 a3)
    (affineDivisionMap_omega_isUnit a1 a3 hΔ)

@[simp] theorem zeroLocalizationToDivision_base (b : AffineCoordinateRing (curve a1 a3)) :
    zeroLocalizationToDivision a1 a3 hΔ (zeroAffineMap a1 a3 b) = affineDivisionMap a1 a3 b :=
  IsLocalization.Away.lift_eq _ (affineDivisionMap_omega_isUnit a1 a3 hΔ) b

def localizedDivisionToDivision : LocalizedDivisionRing a1 a3 →+* AffineDivisionRing a1 a3 :=
  Ideal.Quotient.lift (localizedDivisionIdeal a1 a3) (zeroLocalizationToDivision a1 a3 hΔ)
    (by
      intro b hb
      have hker : localizedDivisionIdeal a1 a3 ≤ RingHom.ker (zeroLocalizationToDivision a1 a3 hΔ) := by
        rw [localizedDivisionIdeal, Ideal.span_le]
        intro x hx
        have hx' : x = zeroAffineMap a1 a3 (affineTriplingPsi a1 a3) := Set.mem_singleton_iff.mp hx
        subst x
        change zeroLocalizationToDivision a1 a3 hΔ
          (zeroAffineMap a1 a3 (affineTriplingPsi a1 a3)) = 0
        rw [zeroLocalizationToDivision_base, affineDivisionMap_psi]
      exact hker hb)

def divisionToLocalizedDivision : AffineDivisionRing a1 a3 →+* LocalizedDivisionRing a1 a3 :=
  Ideal.Quotient.lift (affineDivisionIdeal a1 a3)
    ((localizedDivisionMap a1 a3).comp (zeroAffineMap a1 a3)) (by
      intro b hb
      have hker : affineDivisionIdeal a1 a3 ≤
          RingHom.ker ((localizedDivisionMap a1 a3).comp (zeroAffineMap a1 a3)) := by
        rw [affineDivisionIdeal, Ideal.span_le]
        intro x hx
        have hx' : x = affineTriplingPsi a1 a3 := Set.mem_singleton_iff.mp hx
        subst x
        exact localizedDivisionMap_psi a1 a3
      exact hker hb)

/-- The actual localization and quotient maps are inverse. -/
def localizedDivisionRingEquiv : LocalizedDivisionRing a1 a3 ≃+* AffineDivisionRing a1 a3 :=
  RingEquiv.ofRingHom (localizedDivisionToDivision a1 a3 hΔ)
    (divisionToLocalizedDivision a1 a3) (by
      apply RingHom.ext
      intro b
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change zeroLocalizationToDivision a1 a3 hΔ (zeroAffineMap a1 a3 b) = affineDivisionMap a1 a3 b
      exact zeroLocalizationToDivision_base a1 a3 hΔ b) (by
      have hc : (divisionToLocalizedDivision a1 a3).comp (zeroLocalizationToDivision a1 a3 hΔ) =
          localizedDivisionMap a1 a3 := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (affineTriplingOmega a1 a3))
        apply RingHom.ext
        intro b
        change divisionToLocalizedDivision a1 a3
          (zeroLocalizationToDivision a1 a3 hΔ (zeroAffineMap a1 a3 b)) =
            localizedDivisionMap a1 a3 (zeroAffineMap a1 a3 b)
        rw [zeroLocalizationToDivision_base]
        rfl
      apply RingHom.ext
      intro c
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact DFunLike.congr_fun hc c)

/-- The actual two-coordinate affine zero quotient, with no thickened psi-cube. -/
def zeroAffineQuotientEquiv :
    TriplingZeroAffineDomain a1 a3 ⧸ Ideal.span {zeroAffineU a1 a3, zeroAffineV a1 a3} ≃+*
      AffineDivisionRing a1 a3 :=
  (Ideal.quotEquivOfEq (zeroAffineIdeal_eq_psi a1 a3 hΔ)).trans
    (localizedDivisionRingEquiv a1 a3 hΔ)

theorem zeroAffineQuotientEquiv_base (b : AffineCoordinateRing (curve a1 a3)) :
    zeroAffineQuotientEquiv a1 a3 hΔ
      (Ideal.Quotient.mk _ (zeroAffineMap a1 a3 b)) = affineDivisionMap a1 a3 b :=
  zeroLocalizationToDivision_base a1 a3 hΔ b

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.affineDivisionMap_omega_isUnit
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroAffineQuotientEquiv
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroAffineQuotientEquiv_base
