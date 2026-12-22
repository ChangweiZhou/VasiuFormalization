import RequestProject.Vasiu.StandardModularIntegralLevelThreeAlgebra
import RequestProject.Vasiu.StandardModularIntegralComponentBase

/-!
# The cube root of unity carried by the integral fine level-three algebra

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §1.2 and §9.2: the *type `A₁`*
  representative Shimura variety of this development is the fine level-three
  modular curve, whose field of constants is `ℚ(ζ₃)` because the Weil pairing
  of the two universal level-three sections is a primitive cube root of unity.
* `Va3_src/Va3_2003.tex`, §3.2: the *integral* model of that Shimura variety
  over `Spec O_(v)`, whose scheme of connected components is the corresponding
  integral cyclotomic base.

`RequestProject/Vasiu/StandardModularFineLevelThreeGroupScheme.lean` constructs
the element `ζ = B/(B + C)` of the *rational* fine level-three coordinate ring
and proves that it is a primitive cube root of unity (it is the value
`levelPairing (1,0) (0,1)` of the `μ₃`-pairing on the universal basis).  This
module repeats that construction over the **arbitrary base ring** `R` of
`StandardModularIntegralLevelThreeAlgebra`, in particular over the arithmetic
base `O_(v)` of Va3 §3.2 where the integral model lives, and draws the
consequence used by the finite-level tower:

* `b`, `c` — the images of the two coordinates in `CoordinateRing R`;
* `c_isUnit`, `b_isUnit`, `b_add_c_isUnit` — the units produced by the
  defining relation once `C` has been inverted;
* `quadratic_relation` — the relation `3B² + 3BC + C² = 0` obtained from
  `B³ = (B + C)³` by dividing by the unit `C`;
* `zeta`, `zeta_pow_three`, `zeta_cyclotomic` — the primitive cube root of
  unity `ζ = B/(B + C)` of the integral algebra;
* `cycMap : Extension R →ₐ[R] CoordinateRing R` — hence the integral fine
  level-three algebra is an algebra over the integral cyclotomic base
  `R[X]/(X² + X + 1)` of
  `RequestProject/Vasiu/StandardModularIntegralComponentBase.lean`, compatibly
  with the structure map of `R` (`cycMap_comp_algebraMap`).

Nothing about the modular interpretation of `ζ` over a general base (the Weil
pairing of the universal sections, proved over `ℚ`) is re-derived here; only
the presentation-level statements are.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularIntegralLevelThree

open MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R]

/-! ## 1. The coordinates and the units of the level-three algebra -/

/-- The image of the coordinate `B` in the level-three coordinate algebra over
`R`; over `ℚ` this is `StandardModularFineLevelThreeScheme.b`. -/
def b : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (bBase R)

/-- The image of the coordinate `C` in the level-three coordinate algebra over
`R`; over `ℚ` this is `StandardModularFineLevelThreeScheme.c`. -/
def c : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (cBase R)

/-- The full-level-three relation `B³ = (B + C)³` in the affine quotient ring
over `R`. -/
theorem base_relation : bBase R ^ 3 = (bBase R + cBase R) ^ 3 := by
  have hzero : (Ideal.Quotient.mk (levelIdeal R)) (levelRelation R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simpa [levelRelation, bBase, cBase] using! sub_eq_zero.mp hzero

/-- The same relation in the localized level-three coordinate algebra over
`R`. -/
theorem coordinate_relation : b R ^ 3 = (b R + c R) ^ 3 := by
  have h := congrArg (algebraMap (AffineRing R) (CoordinateRing R)) (base_relation R)
  simpa only [b, c, map_pow, map_add] using! h

/-- `C` is a unit of the level-three coordinate algebra over `R`: it is one of
the three factors of the inverted denominator. -/
theorem c_isUnit : IsUnit (c R) := by
  change IsUnit (algebraMap (AffineRing R) (CoordinateRing R) (cBase R))
  apply IsLocalization.Away.isUnit_of_dvd (denominatorBase R)
  refine ⟨a3Base R * smoothFactorBase R, ?_⟩
  simp only [denominatorBase]
  ring

/-- After inverting `C`, the defining relation `B³ = (B + C)³` becomes the
quadratic relation `3B² + 3BC + C² = 0` (the integral form of
`StandardModularFineLevelThreeScheme.quadratic_relation`). -/
theorem quadratic_relation : 3 * b R ^ 2 + 3 * b R * c R + c R ^ 2 = 0 := by
  have h : c R * (3 * b R ^ 2 + 3 * b R * c R + c R ^ 2) = 0 := by
    linear_combination -coordinate_relation R
  exact (c_isUnit R).mul_right_eq_zero.mp h

theorem b_mul_eq : b R * (-3 * (b R + c R)) = c R ^ 2 := by
  linear_combination -quadratic_relation R

/-- `B` is a unit of the level-three coordinate algebra over `R`. -/
theorem b_isUnit : IsUnit (b R) :=
  isUnit_of_mul_isUnit_left (b_mul_eq R ▸ (c_isUnit R).pow 2)

/-- `B + C` is a unit of the level-three coordinate algebra over `R`. -/
theorem b_add_c_isUnit : IsUnit (b R + c R) :=
  isUnit_of_mul_isUnit_right
    (isUnit_of_mul_isUnit_right (b_mul_eq R ▸ (c_isUnit R).pow 2))

/-! ## 2. The primitive cube root of unity -/

/-- The inverse of the unit `B + C`. -/
def bcInv : CoordinateRing R := (((b_add_c_isUnit R).unit)⁻¹ : (CoordinateRing R)ˣ)

theorem bc_mul_bcInv : (b R + c R) * bcInv R = 1 :=
  (b_add_c_isUnit R).mul_val_inv

theorem bcInv_isUnit : IsUnit (bcInv R) := Units.isUnit _

/-- **The cube root of unity `ζ = B/(B + C)` of the level-three algebra over
`R`**, the integral form of `StandardModularFineLevelThreeScheme.zeta`. -/
def zeta : CoordinateRing R := b R * bcInv R

theorem zeta_pow_three : zeta R ^ 3 = 1 := by
  have h : ((b R + c R) * bcInv R) ^ 3 = 1 := by rw [bc_mul_bcInv, one_pow]
  calc zeta R ^ 3 = b R ^ 3 * bcInv R ^ 3 := by rw [zeta, mul_pow]
    _ = (b R + c R) ^ 3 * bcInv R ^ 3 := by rw [coordinate_relation]
    _ = ((b R + c R) * bcInv R) ^ 3 := by rw [mul_pow]
    _ = 1 := h

theorem zeta_sub_one_isUnit : IsUnit (zeta R - 1) := by
  have h : zeta R - 1 = -(c R * bcInv R) := by
    have hz : zeta R - 1 = b R * bcInv R - (b R + c R) * bcInv R := by
      rw [bc_mul_bcInv, zeta]
    rw [hz]; ring
  rw [h]
  exact ((c_isUnit R).mul (bcInv_isUnit R)).neg

/-- **`ζ` is a primitive cube root of unity**: it satisfies the cyclotomic
relation `ζ² + ζ + 1 = 0` over every base ring `R`. -/
theorem zeta_cyclotomic : zeta R ^ 2 + zeta R + 1 = 0 := by
  refine (zeta_sub_one_isUnit R).mul_right_eq_zero.mp ?_
  have h := zeta_pow_three R
  linear_combination h

/-! ## 3. The integral cyclotomic base maps into the level-three algebra -/

open StandardModularIntegralComponentBase

/-- **The integral fine level-three algebra is an algebra over the integral
cyclotomic base `R[X]/(X² + X + 1)`**, the tautological root going to the
level-three cube root of unity `ζ = B/(B + C)`.

This is the integral form of
`StandardModularFineLevelThreeScheme.cycToCoordinateRing`, which maps `ℚ(ζ₃)`
into the rational fine level-three coordinate ring. -/
def cycMap : Extension R →ₐ[R] CoordinateRing R :=
  AdjoinRoot.liftAlgHom (polynomial R) (Algebra.ofId R (CoordinateRing R)) (zeta R) (by
    simp only [polynomial, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one]
    exact zeta_cyclotomic R)

@[simp] theorem cycMap_root :
    cycMap R (AdjoinRoot.root (polynomial R)) = zeta R :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The cyclotomic base map is compatible with the two structure maps of `R`:
the level-three algebra is an `R[X]/(X²+X+1)`-algebra *over* `R`. -/
theorem cycMap_comp_algebraMap :
    (cycMap R : Extension R →+* CoordinateRing R).comp
        (algebraMap R (Extension R))
      = algebraMap R (CoordinateRing R) := by
  ext x
  exact (cycMap R).commutes x

end StandardModularIntegralLevelThree
end VasiuICM
