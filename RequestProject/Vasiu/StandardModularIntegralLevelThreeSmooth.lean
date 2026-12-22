import RequestProject.Vasiu.StandardModularIntegralLevelThreeAlgebra
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Smoothness of the integral fine level-three modular algebra

The fine level-three presentation of
`RequestProject/Vasiu/StandardModularIntegralLevelThreeAlgebra.lean` is

`CoordinateRing R = (R[B,C]/(B³-(B+C)³))[1/(C·a₃·(a₁³-27a₃))]`.

Since `B³ - (B+C)³ = -C·(3B² + 3BC + C²)` and `C` is inverted, the relation is
equivalent to the *conic* relation `3B² + 3BC + C² = 0`, and the resulting
`R`-algebra is standard smooth of relative dimension one for **any** base ring
`R`: with `T` a variable for the inverse of the denominator, the presentation

`R[B,C,T] / (3B²+3BC+C², d·T - 1)`, `d = C·a₃·(a₁³-27a₃)`,

is submersive for the assignment `(first relation ↦ C, second relation ↦ T)`,
because its Jacobian is `(3B+2C)·d`, and

* `d` is invertible by construction, and
* `(3B+2C)·(3B+C) = 3·(3B²+3BC+C²) - C² = -C²` on the conic, so `3B+2C` is
  invertible as well, `C` being a factor of `d`.

This is the smoothness clause [Va3, 3.2.3 2)] of an integral canonical model,
at the actual integral level-three model.

Main results.

* `quotAlgEquiv` — `R[B,C,T]/(conic, dT-1) ≃ₐ[R] CoordinateRing R`.
* `isStandardSmoothOfRelativeDimension_coordinateRing` — `CoordinateRing R` is
  standard smooth of relative dimension one over `R`.
* `smooth_coordinateRing` — hence `Algebra.Smooth R (CoordinateRing R)`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularIntegralLevelThreeSmooth

open MvPolynomial StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-! ## 1. The relation polynomials, in two and in three variables -/

/-- The conic relation `3B² + 3BC + C²` in `R[B,C]`: the level-three relation
with the invertible factor `C` removed. -/
def conicPoly2 : MvPolynomial (Fin 2) R := 3 * X 0 ^ 2 + 3 * X 0 * X 1 + X 1 ^ 2

/-- `a₁ = 3C - 1` in `R[B,C]`. -/
def a1Poly2 : MvPolynomial (Fin 2) R := 3 * X 1 - 1

/-- `a₃ = -3C² - B - 3BC` in `R[B,C]`. -/
def a3Poly2 : MvPolynomial (Fin 2) R := -3 * X 1 ^ 2 - X 0 - 3 * X 0 * X 1

/-- `a₁³ - 27a₃` in `R[B,C]`. -/
def sfPoly2 : MvPolynomial (Fin 2) R := a1Poly2 R ^ 3 - 27 * a3Poly2 R

/-- The inverted denominator `d = C·a₃·(a₁³-27a₃)` in `R[B,C]`. -/
def dPoly2 : MvPolynomial (Fin 2) R := X 1 * a3Poly2 R * sfPoly2 R

/-- The ambient polynomial ring `R[B,C,T]`. -/
abbrev PolyRing3 : Type := MvPolynomial (Fin 3) R

/-- The conic relation in `R[B,C,T]`. -/
def conicPoly : PolyRing3 R := 3 * X 0 ^ 2 + 3 * X 0 * X 1 + X 1 ^ 2

/-- `a₁ = 3C - 1` in `R[B,C,T]`. -/
def a1Poly : PolyRing3 R := 3 * X 1 - 1

/-- `a₃ = -3C² - B - 3BC` in `R[B,C,T]`. -/
def a3Poly : PolyRing3 R := -3 * X 1 ^ 2 - X 0 - 3 * X 0 * X 1

/-- `a₁³ - 27a₃` in `R[B,C,T]`. -/
def sfPoly : PolyRing3 R := a1Poly R ^ 3 - 27 * a3Poly R

/-- The inverted denominator `d = C·a₃·(a₁³-27a₃)` in `R[B,C,T]`. -/
def dPoly : PolyRing3 R := X 1 * a3Poly R * sfPoly R

/-- The two relations of the presentation. -/
def relPoly : Fin 2 → PolyRing3 R
  | 0 => conicPoly R
  | 1 => dPoly R * X 2 - 1

/-- The presented ring `R[B,C,T]/(3B²+3BC+C², dT-1)`. -/
abbrev QuotRing : Type := PolyRing3 R ⧸ Ideal.span (Set.range (relPoly R))

theorem conicPoly_mem : conicPoly R ∈ Ideal.span (Set.range (relPoly R)) :=
  Ideal.subset_span ⟨0, rfl⟩

theorem dPolyRel_mem : dPoly R * X 2 - 1 ∈ Ideal.span (Set.range (relPoly R)) :=
  Ideal.subset_span ⟨1, rfl⟩

/-! ## 2. The base elements as explicit polynomials -/

theorem a1Base_eq : a1Base R = Ideal.Quotient.mk (levelIdeal R) (a1Poly2 R) := by
  simp [a1Base, a1Poly2, cBase, cPolynomial, map_ofNat]

theorem a3Base_eq : a3Base R = Ideal.Quotient.mk (levelIdeal R) (a3Poly2 R) := by
  simp [a3Base, a3Poly2, bBase, cBase, bPolynomial, cPolynomial, map_ofNat]
  all_goals ring

theorem smoothFactorBase_eq :
    smoothFactorBase R = Ideal.Quotient.mk (levelIdeal R) (sfPoly2 R) := by
  simp [smoothFactorBase, sfPoly2, a1Base_eq, a3Base_eq, map_ofNat]

theorem denominatorBase_eq :
    denominatorBase R = Ideal.Quotient.mk (levelIdeal R) (dPoly2 R) := by
  simp [denominatorBase, dPoly2, a3Base_eq, smoothFactorBase_eq, cBase, cPolynomial]

/-- The level-three relation is `-C` times the conic relation. -/
theorem levelRelation_eq :
    levelRelation R = -(cPolynomial R * conicPoly2 R) := by
  simp only [levelRelation, conicPoly2, bPolynomial, cPolynomial]
  ring

/-! ## 3. From the presented ring to the coordinate ring -/

/-- The image of `B` in the coordinate ring. -/
def bC : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (bBase R)

/-- The image of `C` in the coordinate ring. -/
def cC : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (cBase R)

theorem denominator_isUnit :
    IsUnit (algebraMap (AffineRing R) (CoordinateRing R) (denominatorBase R)) :=
  IsLocalization.Away.algebraMap_isUnit (denominatorBase R)

theorem cC_isUnit : IsUnit (cC R) := by
  have h : IsUnit (algebraMap (AffineRing R) (CoordinateRing R)
      (cBase R * a3Base R * smoothFactorBase R)) := denominator_isUnit R
  rw [map_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

/-- The inverse of the denominator inside the coordinate ring. -/
def invD : CoordinateRing R := ((denominator_isUnit R).unit⁻¹ : (CoordinateRing R)ˣ)

theorem denominator_mul_invD :
    algebraMap (AffineRing R) (CoordinateRing R) (denominatorBase R) * invD R = 1 :=
  (denominator_isUnit R).unit.mul_inv

/-- The evaluation `R[B,C,T] → CoordinateRing R` sending `B, C, T` to `b`, `c`
and the inverse of the denominator. -/
def toCoord : PolyRing3 R →ₐ[R] CoordinateRing R :=
  aeval ![bC R, cC R, invD R]

@[simp] theorem toCoord_X0 : toCoord R (X 0) = bC R := by simp [toCoord]
@[simp] theorem toCoord_X1 : toCoord R (X 1) = cC R := by simp [toCoord]
@[simp] theorem toCoord_X2 : toCoord R (X 2) = invD R := by simp [toCoord]

/-- The inclusion `R[B,C] → R[B,C,T]`. -/
def incl2 : MvPolynomial (Fin 2) R →ₐ[R] PolyRing3 R :=
  aeval ![X 0, X 1]

@[simp] theorem incl2_X0 : incl2 R (X 0) = X 0 := by simp [incl2]
@[simp] theorem incl2_X1 : incl2 R (X 1) = X 1 := by simp [incl2]

@[simp] theorem incl2_conic : incl2 R (conicPoly2 R) = conicPoly R := by
  simp [conicPoly2, conicPoly, map_ofNat]

@[simp] theorem incl2_a1 : incl2 R (a1Poly2 R) = a1Poly R := by
  simp [a1Poly2, a1Poly, map_ofNat]

@[simp] theorem incl2_a3 : incl2 R (a3Poly2 R) = a3Poly R := by
  simp [a3Poly2, a3Poly, map_ofNat]

@[simp] theorem incl2_sf : incl2 R (sfPoly2 R) = sfPoly R := by
  simp [sfPoly2, sfPoly, map_ofNat]

@[simp] theorem incl2_d : incl2 R (dPoly2 R) = dPoly R := by
  simp [dPoly2, dPoly]

/-- **Key compatibility.**  Both `algebraMap ∘ mk` and `toCoord ∘ incl2` are
`R`-algebra maps `R[B,C] → CoordinateRing R` sending `B ↦ b`, `C ↦ c`. -/
theorem algebraMap_mk_eq_toCoord_incl2 (f : MvPolynomial (Fin 2) R) :
    algebraMap (AffineRing R) (CoordinateRing R) (Ideal.Quotient.mk (levelIdeal R) f)
      = toCoord R (incl2 R f) := by
  have h : ((IsScalarTower.toAlgHom R (AffineRing R) (CoordinateRing R)).comp
        (Ideal.Quotient.mkₐ R (levelIdeal R)))
      = (toCoord R).comp (incl2 R) := by
    refine MvPolynomial.algHom_ext ?_
    intro i
    fin_cases i
    · show algebraMap (AffineRing R) (CoordinateRing R) (Ideal.Quotient.mk _ (X 0))
        = toCoord R (incl2 R (X 0))
      rw [incl2_X0, toCoord_X0]
      rfl
    · show algebraMap (AffineRing R) (CoordinateRing R) (Ideal.Quotient.mk _ (X 1))
        = toCoord R (incl2 R (X 1))
      rw [incl2_X1, toCoord_X1]
      rfl
  exact congrArg (fun g : MvPolynomial (Fin 2) R →ₐ[R] CoordinateRing R => g f) h

theorem toCoord_d :
    toCoord R (dPoly R)
      = algebraMap (AffineRing R) (CoordinateRing R) (denominatorBase R) := by
  have h := (algebraMap_mk_eq_toCoord_incl2 R (dPoly2 R)).symm
  rw [incl2_d] at h
  rw [h]
  exact congrArg (algebraMap (AffineRing R) (CoordinateRing R)) (denominatorBase_eq R).symm

/-- The conic relation vanishes in the coordinate ring, `C` being a unit. -/
theorem toCoord_conic : toCoord R (conicPoly R) = 0 := by
  have h0 : Ideal.Quotient.mk (levelIdeal R) (cPolynomial R * conicPoly2 R) = 0 := by
    have h := levelRelation_mk_zero R
    rw [levelRelation_eq R, map_neg, neg_eq_zero] at h
    exact h
  have h1 : toCoord R (incl2 R (cPolynomial R * conicPoly2 R)) = 0 := by
    rw [← algebraMap_mk_eq_toCoord_incl2, h0, map_zero]
  rw [map_mul, incl2_conic] at h1
  have hc : incl2 R (cPolynomial R) = X 1 := incl2_X1 R
  rw [map_mul, hc, toCoord_X1] at h1
  refine (cC_isUnit R).mul_left_cancel ?_
  rw [mul_zero]
  exact h1

theorem toCoord_rel (i : Fin 2) : toCoord R (relPoly R i) = 0 := by
  fin_cases i
  · exact toCoord_conic R
  · show toCoord R (dPoly R * X 2 - 1) = 0
    rw [map_sub, map_mul, toCoord_d, toCoord_X2, map_one, denominator_mul_invD, sub_self]

/-- The induced map from the presented ring. -/
def quotToCoord : QuotRing R →ₐ[R] CoordinateRing R := by
  refine Ideal.Quotient.liftₐ _ (toCoord R) ?_
  intro a ha
  refine Submodule.span_induction (p := fun x _ => toCoord R x = 0) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩; exact toCoord_rel R i
  · exact map_zero _
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro a x _ hx; simp [hx]

@[simp] theorem quotToCoord_mk (f : PolyRing3 R) :
    quotToCoord R (Ideal.Quotient.mk _ f) = toCoord R f := rfl

/-! ## 4. From the coordinate ring to the presented ring -/

theorem incl2_levelRelation :
    incl2 R (levelRelation R) = -(X 1 * conicPoly R) := by
  rw [levelRelation_eq, map_neg, map_mul, incl2_conic]
  simp [cPolynomial]

/-- The affine level-three algebra maps to the presented ring. -/
def affToQuot : AffineRing R →ₐ[R] QuotRing R := by
  refine Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp (incl2 R)) ?_
  intro a ha
  rcases Ideal.mem_span_singleton.mp ha with ⟨t, rfl⟩
  show Ideal.Quotient.mk _ (incl2 R (levelRelation R * t)) = 0
  rw [map_mul, incl2_levelRelation]
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  exact Ideal.mul_mem_right _ _ (neg_mem (Ideal.mul_mem_left _ _ (conicPoly_mem R)))

@[simp] theorem affToQuot_mk (f : MvPolynomial (Fin 2) R) :
    affToQuot R (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (incl2 R f) := rfl

theorem affToQuot_d :
    affToQuot R (denominatorBase R) = Ideal.Quotient.mk _ (dPoly R) := by
  rw [denominatorBase_eq, affToQuot_mk, incl2_d]

theorem mk_dPoly_mul_mk_X2 :
    Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))) (dPoly R) *
      Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))) (X 2) = 1 := by
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))))]
  exact Ideal.Quotient.eq.mpr (by simpa using! dPolyRel_mem R)

theorem affToQuot_denominator_isUnit : IsUnit (affToQuot R (denominatorBase R)) := by
  rw [affToQuot_d]
  exact ⟨⟨_, _, mk_dPoly_mul_mk_X2 R, by rw [mul_comm]; exact mk_dPoly_mul_mk_X2 R⟩, rfl⟩

/-- The induced map from the coordinate ring. -/
def coordToQuotRingHom : CoordinateRing R →+* QuotRing R :=
  IsLocalization.Away.lift (denominatorBase R) (affToQuot_denominator_isUnit R)

theorem coordToQuotRingHom_algebraMap (x : AffineRing R) :
    coordToQuotRingHom R (algebraMap (AffineRing R) (CoordinateRing R) x) = affToQuot R x :=
  IsLocalization.Away.lift_eq _ _ x

/-- The induced map from the coordinate ring, as an `R`-algebra map. -/
def coordToQuot : CoordinateRing R →ₐ[R] QuotRing R where
  toRingHom := coordToQuotRingHom R
  commutes' r := by
    show coordToQuotRingHom R (algebraMap R (CoordinateRing R) r) = algebraMap R (QuotRing R) r
    rw [IsScalarTower.algebraMap_apply R (AffineRing R) (CoordinateRing R),
      coordToQuotRingHom_algebraMap, (affToQuot R).commutes]

theorem coordToQuot_algebraMap (x : AffineRing R) :
    coordToQuot R (algebraMap (AffineRing R) (CoordinateRing R) x) = affToQuot R x :=
  coordToQuotRingHom_algebraMap R x

theorem coordToQuot_invD : coordToQuot R (invD R) = Ideal.Quotient.mk _ (X 2) := by
  have h1 : Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))) (dPoly R) *
      coordToQuot R (invD R) = 1 := by
    rw [← affToQuot_d, ← coordToQuot_algebraMap, ← map_mul, denominator_mul_invD, map_one]
  have h2 := mk_dPoly_mul_mk_X2 R
  calc coordToQuot R (invD R)
      = 1 * coordToQuot R (invD R) := (one_mul _).symm
    _ = (Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))) (dPoly R) *
          Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))) (X 2)) *
          coordToQuot R (invD R) := by rw [h2]
    _ = Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))) (X 2) *
          (Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))) (dPoly R) *
            coordToQuot R (invD R)) := by ring
    _ = Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R))) (X 2) := by rw [h1, mul_one]

/-! ## 5. The two maps are mutually inverse -/

theorem quotToCoord_comp_affToQuot :
    (quotToCoord R).comp (affToQuot R)
      = IsScalarTower.toAlgHom R (AffineRing R) (CoordinateRing R) := by
  refine Ideal.Quotient.algHom_ext R ?_
  refine MvPolynomial.algHom_ext ?_
  intro i
  fin_cases i
  · show quotToCoord R (affToQuot R (Ideal.Quotient.mk _ (X 0))) =
      algebraMap (AffineRing R) (CoordinateRing R) (Ideal.Quotient.mk _ (X 0))
    rw [affToQuot_mk, incl2_X0, quotToCoord_mk, toCoord_X0]
    rfl
  · show quotToCoord R (affToQuot R (Ideal.Quotient.mk _ (X 1))) =
      algebraMap (AffineRing R) (CoordinateRing R) (Ideal.Quotient.mk _ (X 1))
    rw [affToQuot_mk, incl2_X1, quotToCoord_mk, toCoord_X1]
    rfl

theorem quotToCoord_comp_coordToQuot :
    (quotToCoord R).comp (coordToQuot R) = AlgHom.id R (CoordinateRing R) := by
  refine AlgHom.ext fun x => ?_
  show quotToCoord R (coordToQuot R x) = x
  obtain ⟨⟨a, ⟨s, hs⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers (denominatorBase R)) x
  have e' : x * algebraMap (AffineRing R) (CoordinateRing R) s
      = algebraMap (AffineRing R) (CoordinateRing R) a := e
  have key : ∀ y : AffineRing R,
      quotToCoord R (coordToQuot R (algebraMap (AffineRing R) (CoordinateRing R) y))
        = algebraMap (AffineRing R) (CoordinateRing R) y := by
    intro y
    rw [coordToQuot_algebraMap]
    exact congrArg (fun g : AffineRing R →ₐ[R] CoordinateRing R => g y)
      (quotToCoord_comp_affToQuot R)
  have hunit : IsUnit (algebraMap (AffineRing R) (CoordinateRing R) s) :=
    IsLocalization.map_units (M := Submonoid.powers (denominatorBase R))
      (CoordinateRing R) ⟨s, hs⟩
  refine hunit.mul_left_cancel ?_
  calc algebraMap (AffineRing R) (CoordinateRing R) s * quotToCoord R (coordToQuot R x)
      = quotToCoord R (coordToQuot R (x * algebraMap (AffineRing R) (CoordinateRing R) s)) := by
        rw [map_mul, map_mul, key s]; ring
    _ = quotToCoord R (coordToQuot R (algebraMap (AffineRing R) (CoordinateRing R) a)) := by
        rw [e']
    _ = algebraMap (AffineRing R) (CoordinateRing R) a := key a
    _ = algebraMap (AffineRing R) (CoordinateRing R) s * x := by rw [← e']; ring

theorem coordToQuot_comp_quotToCoord :
    (coordToQuot R).comp (quotToCoord R) = AlgHom.id R (QuotRing R) := by
  refine Ideal.Quotient.algHom_ext R ?_
  refine MvPolynomial.algHom_ext ?_
  intro i
  fin_cases i
  · show coordToQuot R (quotToCoord R (Ideal.Quotient.mk _ (X 0))) = Ideal.Quotient.mk _ (X 0)
    rw [quotToCoord_mk, toCoord_X0]
    show coordToQuot R (algebraMap (AffineRing R) (CoordinateRing R) (bBase R)) = _
    rw [coordToQuot_algebraMap]
    show Ideal.Quotient.mk _ (incl2 R (bPolynomial R)) = _
    simp [bPolynomial]
  · show coordToQuot R (quotToCoord R (Ideal.Quotient.mk _ (X 1))) = Ideal.Quotient.mk _ (X 1)
    rw [quotToCoord_mk, toCoord_X1]
    show coordToQuot R (algebraMap (AffineRing R) (CoordinateRing R) (cBase R)) = _
    rw [coordToQuot_algebraMap]
    show Ideal.Quotient.mk _ (incl2 R (cPolynomial R)) = _
    simp [cPolynomial]
  · show coordToQuot R (quotToCoord R (Ideal.Quotient.mk _ (X 2))) = Ideal.Quotient.mk _ (X 2)
    rw [quotToCoord_mk, toCoord_X2, coordToQuot_invD]

/-- **The presented ring is the coordinate ring.** -/
def quotAlgEquiv : QuotRing R ≃ₐ[R] CoordinateRing R :=
  AlgEquiv.ofAlgHom (quotToCoord R) (coordToQuot R)
    (quotToCoord_comp_coordToQuot R) (coordToQuot_comp_quotToCoord R)

/-! ## 6. The presentation is submersive -/

@[simp] theorem pderiv_three (i : Fin 3) : (pderiv i) (3 : PolyRing3 R) = 0 := by
  rw [show (3 : PolyRing3 R) = C 3 from (map_ofNat MvPolynomial.C 3).symm, pderiv_C]

@[simp] theorem pderiv_twentySeven (i : Fin 3) : (pderiv i) (27 : PolyRing3 R) = 0 := by
  rw [show (27 : PolyRing3 R) = C 27 from (map_ofNat MvPolynomial.C 27).symm, pderiv_C]

/-- Abbreviation for the quotient map of the presentation. -/
abbrev mkQ : PolyRing3 R →+* QuotRing R :=
  Ideal.Quotient.mk (Ideal.span (Set.range (relPoly R)))

theorem mkX1_isUnit : IsUnit (mkQ R (X 1)) := by
  refine isUnit_of_mul_isUnit_left (y := mkQ R (a3Poly R * sfPoly R)) ?_
  rw [← map_mul]
  refine ⟨⟨_, mkQ R (X 2), ?_, ?_⟩, rfl⟩
  · have : X 1 * (a3Poly R * sfPoly R) = dPoly R := by rw [dPoly]; ring
    rw [this]
    exact mk_dPoly_mul_mk_X2 R
  · have : X 1 * (a3Poly R * sfPoly R) = dPoly R := by rw [dPoly]; ring
    rw [this, mul_comm]
    exact mk_dPoly_mul_mk_X2 R

/-- `(3B+2C)·(-(3B+C)) = C²` modulo the conic relation, so `3B+2C` is a unit. -/
theorem mk_conicDeriv_isUnit : IsUnit (mkQ R (3 * X 0 + 2 * X 1)) := by
  refine isUnit_of_mul_isUnit_left (y := mkQ R (-(3 * X 0 + X 1))) ?_
  rw [← map_mul]
  have hkey : (3 * X 0 + 2 * X 1) * (-(3 * X 0 + X 1)) - X 1 ^ 2
      = (-3 : PolyRing3 R) * conicPoly R := by
    rw [conicPoly]; ring
  have : mkQ R ((3 * X 0 + 2 * X 1) * (-(3 * X 0 + X 1))) = mkQ R (X 1) ^ 2 := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, hkey]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (conicPoly_mem R))
  rw [this]
  exact (mkX1_isUnit R).pow 2

/-- **The submersive presentation of the level-three algebra.** -/
def preSub : Algebra.PreSubmersivePresentation R (QuotRing R) (Fin 3) (Fin 2) where
  __ := Algebra.Presentation.naive (v := relPoly R)
  map := ![1, 2]
  map_inj := by decide

@[simp] theorem preSub_relation (j : Fin 2) : (preSub R).relation j = relPoly R j := rfl

@[simp] theorem preSub_map (i : Fin 2) : (preSub R).map i = ![1, 2] i := rfl

theorem preSub_jacobiMatrix_det :
    (preSub R).jacobiMatrix.det = (3 * X 0 + 2 * X 1) * dPoly R := by
  rw [Matrix.det_fin_two]
  have h00 : (preSub R).jacobiMatrix 0 0 = 3 * X 0 + 2 * X 1 := by
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    show pderiv 1 (conicPoly R) = _
    simp [conicPoly, pderiv_X]
  have h01 : (preSub R).jacobiMatrix 1 0 = 0 := by
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    show pderiv 2 (conicPoly R) = _
    simp [conicPoly, pderiv_X]
  have h11 : (preSub R).jacobiMatrix 1 1 = dPoly R := by
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    show pderiv 2 (dPoly R * X 2 - 1) = _
    have hd : pderiv (2 : Fin 3) (dPoly R) = 0 := by
      simp [dPoly, a3Poly, sfPoly, a1Poly, pderiv_X]
    simp [hd, pderiv_X]
  rw [h00, h01, h11, mul_zero, sub_zero]

theorem preSub_jacobian_isUnit : IsUnit (preSub R).jacobian := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, preSub_jacobiMatrix_det]
  have h : algebraMap (PolyRing3 R) (QuotRing R) ((3 * X 0 + 2 * X 1) * dPoly R)
      = mkQ R (3 * X 0 + 2 * X 1) * mkQ R (dPoly R) := by
    rw [← map_mul]; rfl
  rw [h]
  refine (mk_conicDeriv_isUnit R).mul ?_
  exact ⟨⟨_, mkQ R (X 2), mk_dPoly_mul_mk_X2 R, by rw [mul_comm]; exact mk_dPoly_mul_mk_X2 R⟩, rfl⟩

/-- **The level-three presentation is submersive.** -/
def subPres : Algebra.SubmersivePresentation R (QuotRing R) (Fin 3) (Fin 2) where
  __ := preSub R
  jacobian_isUnit := preSub_jacobian_isUnit R

theorem subPres_dimension : (subPres R).dimension = 1 := by
  show Nat.card (Fin 3) - Nat.card (Fin 2) = 1
  simp

/-! ## 7. Standard smoothness of the level-three coordinate algebra -/

/-- **The integral fine level-three algebra is standard smooth of relative
dimension one over an arbitrary base ring.**  This is the smoothness clause
[Va3, 3.2.3 2)] of an integral canonical model, for the actual integral
level-three model. -/
theorem isStandardSmoothOfRelativeDimension_coordinateRing :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R (CoordinateRing R) := by
  haveI : Algebra.IsStandardSmoothOfRelativeDimension 1 R (QuotRing R) :=
    (subPres R).isStandardSmoothOfRelativeDimension (subPres_dimension R)
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) (quotAlgEquiv R)

theorem isStandardSmooth_coordinateRing : Algebra.IsStandardSmooth R (CoordinateRing R) := by
  haveI := isStandardSmoothOfRelativeDimension_coordinateRing R
  exact Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1

/-- **The integral fine level-three algebra is smooth over an arbitrary base
ring.** -/
theorem smooth_coordinateRing : Algebra.Smooth R (CoordinateRing R) := by
  haveI := isStandardSmooth_coordinateRing R
  exact ⟨inferInstance, inferInstance⟩

end StandardModularIntegralLevelThreeSmooth
end VasiuICM
