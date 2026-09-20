import RequestProject.Vasiu.StandardModularIntegralLevelThreeCyclotomic

/-!
# The fine level-three algebra as a localized polynomial algebra over the cyclotomic order

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §1.2 and §9.2: the representative
  Shimura variety of the development is the fine level-three modular curve; its
  field of constants is `ℚ(ζ₃)`, and its integral model over `Spec O_(v)` is a
  curve over the integral cyclotomic base `O_(v)[ζ₃]`.
* `Va3_src/Va3_2003.tex`, §3.2 and §6.1.2: the integral model whose
  normalization in the generic object is taken by the source.

`RequestProject/Vasiu/StandardModularIntegralLevelThreeAlgebra.lean` presents
the integral fine level-three coordinate algebra over an arbitrary base ring
`R` as

`CoordinateRing R = (R[B,C]/(B³-(B+C)³))[(C · a₃ · (a₁³-27a₃))⁻¹]`.

`RequestProject/Vasiu/StandardModularIntegralLevelThreeCyclotomic.lean` shows
that it contains the cube root of unity `ζ = B/(B+C)` of the `μ₃`-pairing, and
so is an algebra over the integral cyclotomic base `Extension R = R[X]/(X²+X+1)`
of `RequestProject/Vasiu/StandardModularIntegralComponentBase.lean`.

This module proves the **structure theorem** that was recorded as open in
`CURRENT_FRONTIER.md` ("the full modular integral model is a localization of a
polynomial extension of this component base; the structure theorem identifying
it as such … remains open"):

* `coordinateRingEquiv` — `CoordinateRing R` is isomorphic, as a ring, to the
  localization `Localization.Away (denomPoly R)` of the **polynomial algebra**
  `(Extension R)[X]` over the integral cyclotomic base, away from the image
  `denomPoly R` of the level-three denominator.

The isomorphism is the one dictated by the modular interpretation: the
universal level-three coordinates go to
`B ↦ X`, `C ↦ (ζ² - 1)·X`, and back `ζ ↦ B/(B+C)`, `X ↦ B`; the identity
`C = (ζ²-1)·B` is the relation `3B² + 3BC + C² = 0` rewritten with the cube
root of unity.

This is a purely presentational statement about the coordinate algebra; nothing
about moduli or level structures is used or re-derived here.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularLevelThreePolynomialPresentation

open StandardModularIntegralLevelThree StandardModularIntegralComponentBase
open Polynomial

variable (R : Type) [CommRing R]

/-! ## 1. The polynomial algebra over the integral cyclotomic base -/

/-- The tautological cube root of unity `ζ₃` of the integral cyclotomic base
`Extension R = R[X]/(X²+X+1)`. -/
def zetaExt : Extension R := AdjoinRoot.root (StandardModularIntegralComponentBase.polynomial R)

/-- `ζ² + ζ + 1 = 0` in the integral cyclotomic base. -/
theorem zetaExt_cyclotomic : zetaExt R ^ 2 + zetaExt R + 1 = 0 :=
  root_relation R

/-- `ζ³ = 1` in the integral cyclotomic base. -/
theorem zetaExt_pow_three : zetaExt R ^ 3 = 1 := by
  have h := zetaExt_cyclotomic R
  linear_combination (zetaExt R - 1) * h

/-- The image of the universal coordinate `B` in `(Extension R)[X]`: the
polynomial variable itself. -/
def bPoly : (Extension R)[X] := X

/-- The image of the universal coordinate `C` in `(Extension R)[X]`, dictated
by the relation `C = (ζ² - 1)·B`. -/
def cPoly : (Extension R)[X] := C (zetaExt R ^ 2 - 1) * X

/-- The image of the universal Weierstrass coefficient `a₁ = 3C - 1`. -/
def a1Poly : (Extension R)[X] := 3 * cPoly R - 1

/-- The image of the universal Weierstrass coefficient `a₃ = -3C² - B - 3BC`. -/
def a3Poly : (Extension R)[X] := -3 * cPoly R ^ 2 - bPoly R - 3 * bPoly R * cPoly R

/-- The image of the smoothness factor `a₁³ - 27a₃`. -/
def smoothPoly : (Extension R)[X] := a1Poly R ^ 3 - 27 * a3Poly R

/-- The image of the inverted element `C · a₃ · (a₁³ - 27a₃)`. -/
def denomPoly : (Extension R)[X] := cPoly R * a3Poly R * smoothPoly R

/-- **The localized polynomial algebra over the integral cyclotomic base**:
`(Extension R)[X]` localized away from the image of the level-three
denominator. -/
abbrev PolyModel : Type := Localization.Away (denomPoly R)

/-- `B + C = ζ²·B` in the polynomial presentation. -/
theorem bPoly_add_cPoly : bPoly R + cPoly R = C (zetaExt R ^ 2) * X := by
  unfold bPoly cPoly
  rw [map_sub, map_one]
  ring

/-- The level-three relation `B³ = (B+C)³` holds in the polynomial
presentation, because `ζ` is a cube root of unity. -/
theorem bPoly_pow_three : bPoly R ^ 3 = (bPoly R + cPoly R) ^ 3 := by
  rw [bPoly_add_cPoly]
  have h : (C (zetaExt R ^ 2) : (Extension R)[X]) ^ 3 = 1 := by
    rw [← map_pow, ← map_one C]
    congr 1
    calc (zetaExt R ^ 2) ^ 3 = (zetaExt R ^ 3) ^ 2 := by ring
      _ = 1 := by rw [zetaExt_pow_three]; ring
  calc bPoly R ^ 3 = X ^ 3 := rfl
    _ = (C (zetaExt R ^ 2)) ^ 3 * X ^ 3 := by rw [h]; ring
    _ = (C (zetaExt R ^ 2) * X) ^ 3 := by ring

/-! ## 2. The map from the level-three coordinate algebra -/

/-- The structure map `R → PolyModel R`. -/
def baseHom : R →+* PolyModel R :=
  (algebraMap ((Extension R)[X]) (PolyModel R)).comp
    ((C : Extension R →+* (Extension R)[X]).comp (algebraMap R (Extension R)))

/-- The image of the coordinate `B` in the localized polynomial algebra. -/
def bImg : PolyModel R := algebraMap ((Extension R)[X]) (PolyModel R) (bPoly R)

/-- The image of the coordinate `C` in the localized polynomial algebra. -/
def cImg : PolyModel R := algebraMap ((Extension R)[X]) (PolyModel R) (cPoly R)

/-- The evaluation map of the ambient polynomial ring `R[B,C]`. -/
def preMap : PolynomialRing R →+* PolyModel R :=
  MvPolynomial.eval₂Hom (baseHom R) (fun i : Fin 2 => if i = 0 then bImg R else cImg R)

@[simp] theorem preMap_C (r : R) : preMap R (MvPolynomial.C r) = baseHom R r := by
  simp [preMap]

@[simp] theorem preMap_bPolynomial : preMap R (bPolynomial R) = bImg R := by
  simp [preMap, bPolynomial]

@[simp] theorem preMap_cPolynomial : preMap R (cPolynomial R) = cImg R := by
  simp [preMap, cPolynomial]

theorem preMap_levelRelation : preMap R (levelRelation R) = 0 := by
  have h : bImg R ^ 3 = (bImg R + cImg R) ^ 3 := by
    unfold bImg cImg
    rw [← map_add, ← map_pow, ← map_pow, bPoly_pow_three]
  simp only [levelRelation, map_sub, map_pow, map_add, preMap_bPolynomial,
    preMap_cPolynomial]
  rw [h, sub_self]

/-- The induced map on the affine quotient `R[B,C]/(B³-(B+C)³)`. -/
def affineMapToPoly : AffineRing R →+* PolyModel R :=
  Ideal.Quotient.lift (levelIdeal R) (preMap R) (by
    intro a ha
    rcases Ideal.mem_span_singleton.mp ha with ⟨z, rfl⟩
    rw [map_mul, preMap_levelRelation, zero_mul])

@[simp] theorem affineMapToPoly_mk (f : PolynomialRing R) :
    affineMapToPoly R (Ideal.Quotient.mk _ f) = preMap R f := rfl

@[simp] theorem affineMapToPoly_bBase : affineMapToPoly R (bBase R) = bImg R := by
  simp [bBase]

@[simp] theorem affineMapToPoly_cBase : affineMapToPoly R (cBase R) = cImg R := by
  simp [cBase]

theorem affineMapToPoly_a1Base :
    affineMapToPoly R (a1Base R) = algebraMap ((Extension R)[X]) (PolyModel R) (a1Poly R) := by
  simp only [a1Base, a1Poly, map_sub, map_mul, map_one, map_ofNat,
    affineMapToPoly_cBase, cImg]

theorem affineMapToPoly_a3Base :
    affineMapToPoly R (a3Base R) = algebraMap ((Extension R)[X]) (PolyModel R) (a3Poly R) := by
  simp only [a3Base, a3Poly, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    affineMapToPoly_bBase, affineMapToPoly_cBase, bImg, cImg]

theorem affineMapToPoly_smoothFactorBase :
    affineMapToPoly R (smoothFactorBase R)
      = algebraMap ((Extension R)[X]) (PolyModel R) (smoothPoly R) := by
  simp only [smoothFactorBase, smoothPoly, map_sub, map_mul, map_pow, map_ofNat,
    affineMapToPoly_a1Base, affineMapToPoly_a3Base]

theorem affineMapToPoly_denominatorBase :
    affineMapToPoly R (denominatorBase R)
      = algebraMap ((Extension R)[X]) (PolyModel R) (denomPoly R) := by
  simp only [denominatorBase, denomPoly, map_mul, affineMapToPoly_cBase,
    affineMapToPoly_a3Base, affineMapToPoly_smoothFactorBase, cImg]

/-- The image of the level-three denominator is a unit of the localized
polynomial algebra. -/
theorem isUnit_denomPoly :
    IsUnit (algebraMap ((Extension R)[X]) (PolyModel R) (denomPoly R)) :=
  IsLocalization.map_units (PolyModel R)
    (⟨denomPoly R, Submonoid.mem_powers _⟩ : Submonoid.powers (denomPoly R))

/-- **The comparison map `CoordinateRing R → PolyModel R`.** -/
def toPolyModel : CoordinateRing R →+* PolyModel R :=
  IsLocalization.Away.lift (S := CoordinateRing R) (denominatorBase R)
    (g := affineMapToPoly R)
    (by rw [affineMapToPoly_denominatorBase]; exact isUnit_denomPoly R)

@[simp] theorem toPolyModel_algebraMap (x : AffineRing R) :
    toPolyModel R (algebraMap (AffineRing R) (CoordinateRing R) x) = affineMapToPoly R x :=
  IsLocalization.Away.lift_eq _ _ _

/-- The comparison map is compatible with the two structure maps of the base
ring. -/
theorem toPolyModel_algebraMap_base (r : R) :
    toPolyModel R (algebraMap R (CoordinateRing R) r) = baseHom R r := by
  show toPolyModel R (algebraMap (AffineRing R) (CoordinateRing R)
    (algebraMap R (AffineRing R) r)) = _
  rw [toPolyModel_algebraMap]
  show affineMapToPoly R (Ideal.Quotient.mk (levelIdeal R) (MvPolynomial.C r)) = _
  rw [affineMapToPoly_mk, preMap_C]

/-! ## 3. The map to the level-three coordinate algebra -/

/-- The defining property of the level-three cube root of unity:
`ζ · (B + C) = B`. -/
theorem zeta_mul_b_add_c : zeta R * (b R + c R) = b R := by
  unfold zeta
  calc b R * bcInv R * (b R + c R) = b R * ((b R + c R) * bcInv R) := by ring
    _ = b R := by rw [bc_mul_bcInv]; ring

/-- `C = (ζ² - 1)·B` in the level-three coordinate algebra: the relation
`3B² + 3BC + C² = 0` rewritten with the cube root of unity `ζ = B/(B+C)`. -/
theorem c_eq_zeta_mul_b : c R = (zeta R ^ 2 - 1) * b R := by
  have h1 := zeta_mul_b_add_c R
  have h3 := zeta_pow_three R
  have h2 : zeta R ^ 2 * b R = b R + c R := by
    calc zeta R ^ 2 * b R = zeta R ^ 2 * (zeta R * (b R + c R)) := by rw [h1]
      _ = zeta R ^ 3 * (b R + c R) := by ring
      _ = b R + c R := by rw [h3]; ring
  linear_combination -h2

/-- The evaluation of the polynomial algebra over the cyclotomic base in the
level-three coordinate algebra: `ζ ↦ B/(B+C)` and `X ↦ B`. -/
def fromPolyRing : (Extension R)[X] →+* CoordinateRing R :=
  Polynomial.eval₂RingHom (cycMap R).toRingHom (b R)

@[simp] theorem fromPolyRing_C (a : Extension R) :
    fromPolyRing R (C a) = cycMap R a := by
  simp [fromPolyRing]

@[simp] theorem fromPolyRing_X : fromPolyRing R X = b R := by
  simp [fromPolyRing]

@[simp] theorem fromPolyRing_bPoly : fromPolyRing R (bPoly R) = b R := by
  simp [bPoly]

@[simp] theorem cycMap_zetaExt : cycMap R (zetaExt R) = zeta R := by
  simp [zetaExt]

@[simp] theorem fromPolyRing_cPoly : fromPolyRing R (cPoly R) = c R := by
  simp only [cPoly, map_mul, fromPolyRing_C, fromPolyRing_X, map_sub, map_pow,
    map_one, cycMap_zetaExt]
  exact (c_eq_zeta_mul_b R).symm

@[simp] theorem fromPolyRing_a1Poly :
    fromPolyRing R (a1Poly R) = algebraMap (AffineRing R) (CoordinateRing R) (a1Base R) := by
  simp only [a1Poly, a1Base, map_sub, map_mul, map_one, map_ofNat, fromPolyRing_cPoly]
  rfl

@[simp] theorem fromPolyRing_a3Poly :
    fromPolyRing R (a3Poly R) = algebraMap (AffineRing R) (CoordinateRing R) (a3Base R) := by
  simp only [a3Poly, a3Base, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    fromPolyRing_bPoly, fromPolyRing_cPoly]
  rfl

@[simp] theorem fromPolyRing_smoothPoly :
    fromPolyRing R (smoothPoly R)
      = algebraMap (AffineRing R) (CoordinateRing R) (smoothFactorBase R) := by
  simp only [smoothPoly, smoothFactorBase, map_sub, map_mul, map_pow, map_ofNat,
    fromPolyRing_a1Poly, fromPolyRing_a3Poly]

@[simp] theorem fromPolyRing_denomPoly :
    fromPolyRing R (denomPoly R)
      = algebraMap (AffineRing R) (CoordinateRing R) (denominatorBase R) := by
  simp only [denomPoly, denominatorBase, map_mul, fromPolyRing_cPoly,
    fromPolyRing_a3Poly, fromPolyRing_smoothPoly]
  rfl

/-- The image of the level-three denominator is a unit of the level-three
coordinate algebra: that is what the localization inverts. -/
theorem isUnit_denominatorBase_image :
    IsUnit (algebraMap (AffineRing R) (CoordinateRing R) (denominatorBase R)) :=
  IsLocalization.map_units (CoordinateRing R)
    (⟨denominatorBase R, Submonoid.mem_powers _⟩ : Submonoid.powers (denominatorBase R))

/-- **The comparison map `PolyModel R → CoordinateRing R`.** -/
def fromPolyModel : PolyModel R →+* CoordinateRing R :=
  IsLocalization.Away.lift (S := PolyModel R) (denomPoly R)
    (g := fromPolyRing R)
    (by rw [fromPolyRing_denomPoly]; exact isUnit_denominatorBase_image R)

@[simp] theorem fromPolyModel_algebraMap (f : (Extension R)[X]) :
    fromPolyModel R (algebraMap ((Extension R)[X]) (PolyModel R) f) = fromPolyRing R f :=
  IsLocalization.Away.lift_eq _ _ _

/-! ## 4. The two composites are the identity -/

theorem fromPolyModel_toPolyModel :
    (fromPolyModel R).comp (toPolyModel R) = RingHom.id (CoordinateRing R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominatorBase R))
  apply RingHom.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := levelIdeal R) x
  show fromPolyModel R (toPolyModel R
      (algebraMap (AffineRing R) (CoordinateRing R) (Ideal.Quotient.mk _ f)))
    = algebraMap (AffineRing R) (CoordinateRing R) (Ideal.Quotient.mk _ f)
  rw [toPolyModel_algebraMap, affineMapToPoly_mk]
  revert f
  have key : (fromPolyModel R).comp (preMap R)
      = ((algebraMap (AffineRing R) (CoordinateRing R)).comp
          (Ideal.Quotient.mk (levelIdeal R))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      show fromPolyModel R (preMap R (MvPolynomial.C r)) = _
      rw [preMap_C]
      show fromPolyModel R (algebraMap ((Extension R)[X]) (PolyModel R)
          (C (algebraMap R (Extension R) r))) = _
      rw [fromPolyModel_algebraMap, fromPolyRing_C]
      rw [(cycMap R).commutes r]
      rfl
    · intro i
      fin_cases i
      · show fromPolyModel R (preMap R (bPolynomial R)) = _
        rw [preMap_bPolynomial]
        show fromPolyModel R (algebraMap ((Extension R)[X]) (PolyModel R) (bPoly R)) = _
        rw [fromPolyModel_algebraMap, fromPolyRing_bPoly]
        rfl
      · show fromPolyModel R (preMap R (cPolynomial R)) = _
        rw [preMap_cPolynomial]
        show fromPolyModel R (algebraMap ((Extension R)[X]) (PolyModel R) (cPoly R)) = _
        rw [fromPolyModel_algebraMap, fromPolyRing_cPoly]
        rfl
  intro f
  exact congrArg (fun F : PolynomialRing R →+* CoordinateRing R => F f) key

/-- Two ring homomorphisms out of `(Extension R)[X]` agreeing on the image of
`R`, on the cube root of unity and on the variable are equal. -/
theorem polyRing_hom_ext {T : Type} [CommRing T] (f g : (Extension R)[X] →+* T)
    (hR : ∀ r : R, f (C (algebraMap R (Extension R) r)) = g (C (algebraMap R (Extension R) r)))
    (hzeta : f (C (zetaExt R)) = g (C (zetaExt R)))
    (hX : f X = g X) : f = g := by
  apply Polynomial.ringHom_ext _ hX
  intro a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective (g := StandardModularIntegralComponentBase.polynomial R) a
  induction q using Polynomial.induction_on with
  | C r =>
      have : (AdjoinRoot.mk (StandardModularIntegralComponentBase.polynomial R))
          (Polynomial.C r) = algebraMap R (Extension R) r := rfl
      rw [this]
      exact hR r
  | add q₁ q₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
  | monomial n r _ =>
      have hmk : (AdjoinRoot.mk (StandardModularIntegralComponentBase.polynomial R))
          (Polynomial.C r * Polynomial.X ^ (n + 1))
          = algebraMap R (Extension R) r * zetaExt R ^ (n + 1) := by
        rw [map_mul, map_pow]
        rfl
      rw [hmk, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, hzeta, hR r]

/-- `ζ² · B` divides the inverted denominator, so its image is a unit of the
localized polynomial algebra. -/
theorem zetaSq_mul_X_dvd_denomPoly :
    (C (zetaExt R ^ 2) * X : (Extension R)[X]) ∣ denomPoly R := by
  have h1 : (C (zetaExt R ^ 2) : (Extension R)[X]) * C (zetaExt R) = 1 := by
    rw [← map_mul, ← map_one C]
    congr 1
    calc zetaExt R ^ 2 * zetaExt R = zetaExt R ^ 3 := by ring
      _ = 1 := zetaExt_pow_three R
  refine ⟨C (zetaExt R) * (C (zetaExt R ^ 2 - 1) * (a3Poly R * smoothPoly R)), ?_⟩
  unfold denomPoly cPoly
  linear_combination (-(X * C (zetaExt R ^ 2 - 1) * a3Poly R * smoothPoly R)) * h1

theorem toPolyModel_b : toPolyModel R (b R) = bImg R := by
  show toPolyModel R (algebraMap (AffineRing R) (CoordinateRing R) (bBase R)) = _
  rw [toPolyModel_algebraMap, affineMapToPoly_bBase]

theorem toPolyModel_c : toPolyModel R (c R) = cImg R := by
  show toPolyModel R (algebraMap (AffineRing R) (CoordinateRing R) (cBase R)) = _
  rw [toPolyModel_algebraMap, affineMapToPoly_cBase]

theorem bImg_add_cImg :
    bImg R + cImg R = algebraMap ((Extension R)[X]) (PolyModel R) (C (zetaExt R ^ 2) * X) := by
  unfold bImg cImg
  rw [← map_add, bPoly_add_cPoly]

theorem isUnit_bImg_add_cImg : IsUnit (bImg R + cImg R) := by
  rw [bImg_add_cImg]
  exact isUnit_of_dvd_unit (map_dvd _ (zetaSq_mul_X_dvd_denomPoly R)) (isUnit_denomPoly R)

/-- The cube root of unity of the level-three algebra goes to the tautological
cube root of unity of the cyclotomic order. -/
theorem toPolyModel_zeta :
    toPolyModel R (zeta R)
      = algebraMap ((Extension R)[X]) (PolyModel R) (C (zetaExt R)) := by
  refine (isUnit_bImg_add_cImg R).mul_left_cancel ?_
  have hleft : (bImg R + cImg R) * toPolyModel R (zeta R) = bImg R := by
    rw [← toPolyModel_b R, ← toPolyModel_c R, ← map_add, ← map_mul]
    rw [show (b R + c R) * zeta R = zeta R * (b R + c R) from mul_comm _ _,
      zeta_mul_b_add_c]
  have hright : (bImg R + cImg R) *
      algebraMap ((Extension R)[X]) (PolyModel R) (C (zetaExt R)) = bImg R := by
    rw [bImg_add_cImg, ← map_mul]
    have h1 : (C (zetaExt R ^ 2) * X : (Extension R)[X]) * C (zetaExt R) = bPoly R := by
      have h2 : (C (zetaExt R ^ 2) : (Extension R)[X]) * C (zetaExt R) = 1 := by
        rw [← map_mul, ← map_one C]
        congr 1
        calc zetaExt R ^ 2 * zetaExt R = zetaExt R ^ 3 := by ring
          _ = 1 := zetaExt_pow_three R
      unfold bPoly
      linear_combination X * h2
    rw [h1]
    rfl
  rw [hleft, hright]

theorem toPolyModel_fromPolyModel :
    (toPolyModel R).comp (fromPolyModel R) = RingHom.id (PolyModel R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denomPoly R))
  have key : ((toPolyModel R).comp (fromPolyModel R)).comp
        (algebraMap ((Extension R)[X]) (PolyModel R))
      = (RingHom.id (PolyModel R)).comp (algebraMap ((Extension R)[X]) (PolyModel R)) := by
    apply polyRing_hom_ext R
    · intro r
      show toPolyModel R (fromPolyModel R (algebraMap ((Extension R)[X]) (PolyModel R)
          (C (algebraMap R (Extension R) r)))) = _
      rw [fromPolyModel_algebraMap, fromPolyRing_C, (cycMap R).commutes r]
      show toPolyModel R (algebraMap (AffineRing R) (CoordinateRing R)
        (algebraMap R (AffineRing R) r)) = _
      rw [toPolyModel_algebraMap]
      show affineMapToPoly R (Ideal.Quotient.mk (levelIdeal R) (MvPolynomial.C r)) = _
      rw [affineMapToPoly_mk, preMap_C]
      rfl
    · show toPolyModel R (fromPolyModel R (algebraMap ((Extension R)[X]) (PolyModel R)
          (C (zetaExt R)))) = _
      rw [fromPolyModel_algebraMap, fromPolyRing_C, cycMap_zetaExt, toPolyModel_zeta]
      rfl
    · show toPolyModel R (fromPolyModel R (algebraMap ((Extension R)[X]) (PolyModel R) X)) = _
      rw [fromPolyModel_algebraMap, fromPolyRing_X, toPolyModel_b]
      rfl
  exact key

/-- **The structure theorem: the integral fine level-three coordinate algebra
is a localization of the polynomial algebra over the integral cyclotomic
base.** -/
def coordinateRingEquiv : CoordinateRing R ≃+* PolyModel R where
  toFun := toPolyModel R
  invFun := fromPolyModel R
  left_inv := fun x => congrArg (fun F : CoordinateRing R →+* CoordinateRing R => F x)
    (fromPolyModel_toPolyModel R)
  right_inv := fun x => congrArg (fun F : PolyModel R →+* PolyModel R => F x)
    (toPolyModel_fromPolyModel R)
  map_mul' := map_mul _
  map_add' := map_add _

end StandardModularLevelThreePolynomialPresentation
end VasiuICM
