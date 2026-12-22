import RequestProject.Vasiu.StandardModularIntegralLevelThreeCyclotomic

/-!
# Evaluating the fine level-three coordinate algebra at a point

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §1.2 and §9.2: the representative
  Shimura variety of the development is the fine level-three modular curve,
  presented by the explicit coordinate algebra
  `R[B,C]/(B³-(B+C)³)` with `C·a₃·(a₁³-27a₃)` inverted.

`RequestProject/Vasiu/StandardModularIntegralLevelThreeFibre.lean` evaluates
that algebra at a point of the level-three curve with values in a **field**.
This module repeats the construction with values in an arbitrary commutative
algebra in which the level-three denominator becomes a unit; this is what is
needed both to evaluate at a point of a coordinate algebra (the modular
involution of
`RequestProject/Vasiu/StandardModularLevelThreeSignInvolution.lean`) and to
evaluate at a non-integral point of the generic fibre
(`RequestProject/Vasiu/StandardModularLevelThreeNoExtensionProperty.lean`).

It also records the coordinates of an element of the quadratic cyclotomic
extension `R[X]/(X²+X+1)` in the basis `{1, ζ}`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularLevelThreeEvaluation

open StandardModularIntegralLevelThree StandardModularIntegralComponentBase

/-! ## 1. Evaluating the level-three algebra at a point of an arbitrary algebra -/

section Eval

open MvPolynomial

variable {A : Type} [CommRing A] {L : Type} [CommRing L] [Algebra A L] (bb cc : L)

/-- Evaluation of the ambient polynomial algebra `A[B,C]` at a point `(bb, cc)`
of an arbitrary `A`-algebra `L`.  (The corresponding construction of
`StandardModularIntegralLevelThreeFibre` requires `L` to be a field.) -/
def evalPoly : MvPolynomial (Fin 2) A →ₐ[A] L := aeval ![bb, cc]

@[simp] theorem evalPoly_X0 : evalPoly (A := A) bb cc (X 0) = bb := by simp [evalPoly]
@[simp] theorem evalPoly_X1 : evalPoly (A := A) bb cc (X 1) = cc := by simp [evalPoly]

variable (hrel : bb ^ 3 = (bb + cc) ^ 3)

include hrel in
theorem evalPoly_levelRelation : evalPoly (A := A) bb cc (levelRelation A) = 0 := by
  simp only [levelRelation, bPolynomial, cPolynomial, map_sub, map_pow, map_add,
    evalPoly_X0, evalPoly_X1]
  rw [hrel, sub_self]

/-- Evaluation of the affine level-three algebra at a point of the level-three
relation. -/
def evalAffine : AffineRing A →ₐ[A] L := by
  refine Ideal.Quotient.liftₐ _ (evalPoly (A := A) bb cc) ?_
  intro a ha
  rcases Ideal.mem_span_singleton.mp ha with ⟨z, rfl⟩
  rw [map_mul, evalPoly_levelRelation bb cc hrel, zero_mul]

@[simp] theorem evalAffine_mk (f : MvPolynomial (Fin 2) A) :
    evalAffine bb cc hrel (Ideal.Quotient.mk _ f) = evalPoly (A := A) bb cc f := rfl

@[simp] theorem evalAffine_bBase : evalAffine bb cc hrel (bBase A) = bb := by
  simp [bBase, bPolynomial]

@[simp] theorem evalAffine_cBase : evalAffine bb cc hrel (cBase A) = cc := by
  simp [cBase, cPolynomial]

theorem evalAffine_denominatorBase :
    evalAffine bb cc hrel (denominatorBase A)
      = cc * (-3 * cc ^ 2 - bb - 3 * bb * cc) *
        ((3 * cc - 1) ^ 3 - 27 * (-3 * cc ^ 2 - bb - 3 * bb * cc)) := by
  simp only [denominatorBase, smoothFactorBase, a1Base, a3Base, map_mul, map_sub,
    map_pow, map_neg, map_one, map_ofNat, evalAffine_bBase, evalAffine_cBase]

variable (hd : IsUnit (cc * (-3 * cc ^ 2 - bb - 3 * bb * cc) *
  ((3 * cc - 1) ^ 3 - 27 * (-3 * cc ^ 2 - bb - 3 * bb * cc))))

include hd in
theorem evalAffine_denominatorBase_isUnit :
    IsUnit ((evalAffine bb cc hrel).toRingHom (denominatorBase A)) := by
  show IsUnit (evalAffine bb cc hrel (denominatorBase A))
  rw [evalAffine_denominatorBase]
  exact hd

include hd in
/-- The underlying ring map of the evaluation of the level-three coordinate
algebra at a point of the curve. -/
def evalCoordinateHom : CoordinateRing A →+* L :=
  IsLocalization.Away.lift (S := CoordinateRing A) (denominatorBase A)
    (g := (evalAffine bb cc hrel).toRingHom)
    (evalAffine_denominatorBase_isUnit bb cc hrel hd)

@[simp] theorem evalCoordinateHom_algebraMap (x : AffineRing A) :
    evalCoordinateHom bb cc hrel hd (algebraMap (AffineRing A) (CoordinateRing A) x)
      = evalAffine bb cc hrel x :=
  IsLocalization.Away.lift_eq _ _ _

include hd in
/-- **Evaluation of the level-three coordinate algebra at a point of the curve**,
for an arbitrary target algebra in which the level-three denominator becomes a
unit. -/
def evalCoordinate : CoordinateRing A →ₐ[A] L where
  toRingHom := evalCoordinateHom bb cc hrel hd
  commutes' x := by
    show evalCoordinateHom bb cc hrel hd (algebraMap A (CoordinateRing A) x) = _
    rw [IsScalarTower.algebraMap_apply A (AffineRing A) (CoordinateRing A),
      evalCoordinateHom_algebraMap]
    exact (evalAffine bb cc hrel).commutes x

@[simp] theorem evalCoordinate_apply (x : CoordinateRing A) :
    evalCoordinate bb cc hrel hd x = evalCoordinateHom bb cc hrel hd x := rfl

@[simp] theorem evalCoordinate_b :
    evalCoordinate bb cc hrel hd (StandardModularIntegralLevelThree.b A) = bb := by
  rw [evalCoordinate_apply, StandardModularIntegralLevelThree.b,
    evalCoordinateHom_algebraMap, evalAffine_bBase]

@[simp] theorem evalCoordinate_c :
    evalCoordinate bb cc hrel hd (StandardModularIntegralLevelThree.c A) = cc := by
  rw [evalCoordinate_apply, StandardModularIntegralLevelThree.c,
    evalCoordinateHom_algebraMap, evalAffine_cBase]

end Eval

/-! ## 2. An extensionality principle for the level-three coordinate algebra -/

section Ext

variable {A : Type} [CommRing A] {L : Type} [CommRing L] [Algebra A L]

/-- **Two `A`-algebra maps out of the level-three coordinate algebra agree as
soon as they agree on the two coordinates `B` and `C`.**  The coordinate
algebra is a localization of a quotient of `A[B,C]`, so it is generated by
`B` and `C` as an `A`-algebra. -/
theorem coordinate_algHom_ext (f g : CoordinateRing A →ₐ[A] L)
    (hb : f (StandardModularIntegralLevelThree.b A)
      = g (StandardModularIntegralLevelThree.b A))
    (hc : f (StandardModularIntegralLevelThree.c A)
      = g (StandardModularIntegralLevelThree.c A)) : f = g := by
  have key : ∀ y : MvPolynomial (Fin 2) A,
      f (algebraMap (AffineRing A) (CoordinateRing A) (Ideal.Quotient.mk _ y))
        = g (algebraMap (AffineRing A) (CoordinateRing A) (Ideal.Quotient.mk _ y)) := by
    intro y
    induction y using MvPolynomial.induction_on with
    | C a =>
        have hCa : (algebraMap (AffineRing A) (CoordinateRing A)
            (Ideal.Quotient.mk (levelIdeal A) (MvPolynomial.C a)))
            = algebraMap A (CoordinateRing A) a := rfl
        rw [hCa, AlgHom.commutes, AlgHom.commutes]
    | add q r hq hr => rw [map_add, map_add, map_add, map_add, hq, hr]
    | mul_X q i hq =>
        have hstep : ∀ h : CoordinateRing A →ₐ[A] L,
            h (algebraMap (AffineRing A) (CoordinateRing A)
                (Ideal.Quotient.mk (levelIdeal A) (q * MvPolynomial.X i)))
              = h (algebraMap (AffineRing A) (CoordinateRing A)
                  (Ideal.Quotient.mk (levelIdeal A) q)) *
                h (algebraMap (AffineRing A) (CoordinateRing A)
                  (Ideal.Quotient.mk (levelIdeal A) (MvPolynomial.X i))) := by
          intro h
          rw [map_mul, map_mul, map_mul]
        rw [hstep f, hstep g, hq]
        congr 1
        fin_cases i
        · exact hb
        · exact hc
  have hring : (f : CoordinateRing A →+* L).comp
        (algebraMap (AffineRing A) (CoordinateRing A))
      = (g : CoordinateRing A →+* L).comp
        (algebraMap (AffineRing A) (CoordinateRing A)) := by
    refine RingHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := levelIdeal A) x
    exact key y
  exact AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (denominatorBase A)) hring)

end Ext

/-! ## 3. The remaining units of the level-three coordinate algebra -/

section Units

variable (R : Type) [CommRing R]

/-- The universal Weierstrass coefficient `a₃` in the level-three coordinate
algebra. -/
def a3 : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (a3Base R)

/-- The smoothness factor `a₁³ - 27a₃` in the level-three coordinate algebra. -/
def sf : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (smoothFactorBase R)

/-- `a₃` is a unit: it is one of the three factors of the inverted
denominator. -/
theorem a3_isUnit : IsUnit (a3 R) := by
  apply IsLocalization.Away.isUnit_of_dvd (denominatorBase R)
  exact ⟨cBase R * smoothFactorBase R, by simp only [denominatorBase]; ring⟩

/-- `a₁³ - 27a₃` is a unit: it is one of the three factors of the inverted
denominator. -/
theorem sf_isUnit : IsUnit (sf R) := by
  apply IsLocalization.Away.isUnit_of_dvd (denominatorBase R)
  exact ⟨cBase R * a3Base R, by simp only [denominatorBase]; ring⟩

theorem a3_eq : a3 R = -3 * StandardModularIntegralLevelThree.c R ^ 2
    - StandardModularIntegralLevelThree.b R
    - 3 * StandardModularIntegralLevelThree.b R * StandardModularIntegralLevelThree.c R := by
  show algebraMap (AffineRing R) (CoordinateRing R) (a3Base R) = _
  simp only [a3Base, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  rfl

theorem sf_eq : sf R = (3 * StandardModularIntegralLevelThree.c R - 1) ^ 3 - 27 * a3 R := by
  show algebraMap (AffineRing R) (CoordinateRing R) (smoothFactorBase R) = _
  simp only [smoothFactorBase, a1Base, map_sub, map_mul, map_pow, map_one, map_ofNat]
  rfl

end Units

/-! ## 4. Coordinates in the quadratic cyclotomic extension -/

section Coordinates

variable {F : Type} [CommRing F] [Nontrivial F]

/-- The two coordinates of an element of `F[X]/(X²+X+1)` in the basis
`{1, ζ}` are uniquely determined. -/
theorem coords_eq_zero {a b : F}
    (h : algebraMap F (Extension F) a
        + algebraMap F (Extension F) b * AdjoinRoot.root (polynomial F) = 0) :
    a = 0 ∧ b = 0 := by
  have h1 : a • (basis F 0) + b • (basis F 1) = 0 := by
    rw [basis_zero, basis_one, Algebra.smul_def, Algebra.smul_def, mul_one]
    exact h
  have hli := (basis F).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have h2 := hli ![a, b] (by simpa [Fin.sum_univ_two] using! h1)
  exact ⟨h2 0, h2 1⟩

/-- An element of `F[X]/(X²+X+1)` with a nonzero `ζ`-coordinate is nonzero. -/
theorem ne_zero_of_coord_one_ne_zero {a b : F} (hb : b ≠ 0) :
    algebraMap F (Extension F) a
      + algebraMap F (Extension F) b * AdjoinRoot.root (polynomial F) ≠ 0 := by
  intro h
  exact hb (coords_eq_zero h).2

end Coordinates


end StandardModularLevelThreeEvaluation
end VasiuICM
