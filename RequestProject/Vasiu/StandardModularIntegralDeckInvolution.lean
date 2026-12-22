import RequestProject.Vasiu.StandardModularIntegralLevelThreeAlgebra
import RequestProject.Vasiu.StandardModularDeckInvolution

/-!
# The integral deck involution of the level-three model

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement
  `(G₁,X₁,H₁) ↦ (G₁^{ad},X₁^{ad},H₁^{ad})`; at level three the covering
  `cover → adjoint` is the degree-two quotient by the deck involution.
* `Va3_src/Va3_2003.tex`, §3.2: the arithmetic base `ℤ_(p)` over which the
  integral canonical model lives.

`StandardModularDeckInvolution` constructs the deck involution

`σ : B ↦ B + C,  C ↦ -C`

of the **rational** fine level-three coordinate ring.  Its defining formulas
are integral, so the same construction works verbatim over an arbitrary
commutative base ring `R` — in particular over the arithmetic base of the
integral canonical model.  This module carries it out:

* `sigmaPoly`, `sigmaAffine`, `sigmaRingHom` — the deck substitution on the
  polynomial ring `R[B,C]`, on the affine ring `R[B,C]/(B³-(B+C)³)` and on the
  localized level-three coordinate ring `CoordinateRing R`; the two
  verifications that the inverted locus is preserved are the explicit integral
  divisibility identities `sigmaA3_mul_deckWitness` and
  `sigmaSmooth_mul_bCube`;
* `sigmaRingHom_sigmaRingHom` — it is an involution;
* `sigmaRingHom_rat` — over `ℚ` it **is** the already formalized rational deck
  involution `StandardModularDeckInvolution.sigmaRingHom`, so the generic fibre
  of the integral deck automorphism is the rational one;
* `coordMap_sigmaRingHom` — the integral deck automorphism commutes with every
  base change `R → K`, which is the scheme-theoretic statement that the generic
  fibre of the integral automorphism is the automorphism of the generic fibre.

No new abstract finite-group action is introduced: the explicit ring
automorphism is what the order-two quotient of the integral model uses.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace VasiuICM
namespace StandardModularIntegralDeckInvolution

open StandardModularIntegralLevelThree

/-! ## 1. The level-three coordinates over an arbitrary base -/

section Base

variable (R : Type) [CommRing R]

/-- The coordinate `B` in the localized level-three algebra over `R`. -/
def b : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (bBase R)

/-- The coordinate `C` in the localized level-three algebra over `R`. -/
def c : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (cBase R)

/-- The coefficient `a₃` in the localized level-three algebra over `R`. -/
def a3 : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (a3Base R)

/-- The smoothness factor `a₁³ - 27a₃` over `R`. -/
def smoothFactor : CoordinateRing R :=
  algebraMap (AffineRing R) (CoordinateRing R) (smoothFactorBase R)

theorem a3_isUnit : IsUnit (a3 R) := by
  change IsUnit (algebraMap (AffineRing R) (CoordinateRing R) (a3Base R))
  apply IsLocalization.Away.isUnit_of_dvd (denominatorBase R)
  refine ⟨cBase R * smoothFactorBase R, ?_⟩
  simp only [denominatorBase]
  ring

theorem smoothFactor_isUnit : IsUnit (smoothFactor R) := by
  change IsUnit (algebraMap (AffineRing R) (CoordinateRing R) (smoothFactorBase R))
  apply IsLocalization.Away.isUnit_of_dvd (denominatorBase R)
  refine ⟨cBase R * a3Base R, ?_⟩
  simp only [denominatorBase]
  ring

theorem c_isUnit : IsUnit (c R) := by
  change IsUnit (algebraMap (AffineRing R) (CoordinateRing R) (cBase R))
  apply IsLocalization.Away.isUnit_of_dvd (denominatorBase R)
  refine ⟨a3Base R * smoothFactorBase R, ?_⟩
  simp only [denominatorBase]
  ring

theorem a3_formula : a3 R = -3 * c R ^ 2 - b R - 3 * b R * c R := by
  simp only [a3, a3Base, b, c, map_sub, map_neg, map_mul, map_pow, map_ofNat]

theorem smoothFactor_formula :
    smoothFactor R = (3 * c R - 1) ^ 3 - 27 * (-3 * c R ^ 2 - b R - 3 * b R * c R) := by
  simp only [smoothFactor, smoothFactorBase, a1Base, a3Base, b, c, map_sub, map_neg,
    map_mul, map_pow, map_ofNat, map_one]

theorem base_relation : bBase R ^ 3 = (bBase R + cBase R) ^ 3 := by
  have hzero : (Ideal.Quotient.mk (levelIdeal R)) (levelRelation R) = 0 :=
    levelRelation_mk_zero R
  simpa [levelRelation, bBase, cBase] using! sub_eq_zero.mp hzero

theorem coordinate_relation : b R ^ 3 = (b R + c R) ^ 3 := by
  have h := congrArg
    (fun x : AffineRing R => algebraMap (AffineRing R) (CoordinateRing R) x)
    (base_relation R)
  simpa only [b, c, map_pow, map_add] using! h

/-- In the localized coordinate ring the level relation `B³ = (B+C)³` becomes
the conic relation `3B² + 3BC + C² = 0`, because `C` is inverted. -/
theorem coordinate_conic : 3 * b R ^ 2 + 3 * b R * c R + c R ^ 2 = 0 := by
  have h : c R * (3 * b R ^ 2 + 3 * b R * c R + c R ^ 2) = 0 := by
    linear_combination -coordinate_relation R
  exact ((c_isUnit R).mul_right_eq_zero).mp h

/-- `B` is a unit of the localized coordinate ring: `B·(-3B-3C) = C²`. -/
theorem b_isUnit : IsUnit (b R) := by
  have h : b R * (-3 * b R - 3 * c R) = c R ^ 2 := by
    linear_combination -coordinate_conic R
  have hu : IsUnit (b R * (-3 * b R - 3 * c R)) := by
    rw [h]
    exact (c_isUnit R).pow 2
  exact isUnit_of_mul_isUnit_left hu

/-! ## 2. The deck substitution -/

/-- The deck substitution `B ↦ B + C`, `C ↦ -C` on `R[B,C]`. -/
def sigmaPoly : PolynomialRing R →ₐ[R] PolynomialRing R :=
  MvPolynomial.aeval fun i => if i = 0 then bPolynomial R + cPolynomial R else -cPolynomial R

@[simp] theorem sigmaPoly_b : sigmaPoly R (bPolynomial R) = bPolynomial R + cPolynomial R := by
  simp [sigmaPoly, bPolynomial]

@[simp] theorem sigmaPoly_c : sigmaPoly R (cPolynomial R) = -cPolynomial R := by
  simp [sigmaPoly, cPolynomial]

theorem sigmaPoly_sigmaPoly (f : PolynomialRing R) : sigmaPoly R (sigmaPoly R f) = f := by
  have hcomp : (sigmaPoly R).comp (sigmaPoly R) = AlgHom.id R (PolynomialRing R) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;>
      simp [AlgHom.comp_apply, sigmaPoly, bPolynomial, cPolynomial]
  exact congrArg (fun g : PolynomialRing R →ₐ[R] PolynomialRing R => g f) hcomp

theorem sigmaPoly_levelRelation : sigmaPoly R (levelRelation R) = -levelRelation R := by
  simp only [levelRelation, map_sub, map_pow, map_add, sigmaPoly_b, sigmaPoly_c]
  ring

/-- The deck substitution descends to `R[B,C]/(B³-(B+C)³)`. -/
def sigmaAffine : AffineRing R →+* AffineRing R :=
  Ideal.Quotient.lift (levelIdeal R)
    ((Ideal.Quotient.mk (levelIdeal R)).comp (sigmaPoly R).toRingHom) (by
      intro f hf
      rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
      have h : sigmaPoly R (levelRelation R * g) ∈ levelIdeal R := by
        rw [map_mul, sigmaPoly_levelRelation]
        exact Ideal.mul_mem_right _ _
          (neg_mem (Ideal.subset_span (Set.mem_singleton _)))
      simpa using! Ideal.Quotient.eq_zero_iff_mem.mpr h)

@[simp] theorem sigmaAffine_mk (f : PolynomialRing R) :
    sigmaAffine R (Ideal.Quotient.mk (levelIdeal R) f) =
      Ideal.Quotient.mk (levelIdeal R) (sigmaPoly R f) := rfl

@[simp] theorem sigmaAffine_bBase : sigmaAffine R (bBase R) = bBase R + cBase R := by
  simp [bBase, cBase]

@[simp] theorem sigmaAffine_cBase : sigmaAffine R (cBase R) = -cBase R := by
  simp [cBase]

theorem sigmaAffine_sigmaAffine (x : AffineRing R) : sigmaAffine R (sigmaAffine R x) = x := by
  induction x using Quotient.inductionOn with
  | h f =>
    change sigmaAffine R (sigmaAffine R (Ideal.Quotient.mk (levelIdeal R) f)) = _
    rw [sigmaAffine_mk, sigmaAffine_mk, sigmaPoly_sigmaPoly]
    rfl

/-! ## 3. The inverted locus is preserved -/

/-- The image of `a₃` under the deck substitution. -/
def sigmaA3 : CoordinateRing R := 3 * b R * c R - b R - c R

/-- The image of the smoothness factor under the deck substitution. -/
def sigmaSmooth : CoordinateRing R := (-3 * c R - 1) ^ 3 - 27 * sigmaA3 R

/-- The explicit witness of the divisibility `σ(a₃) ∣ a₃²·(a₁³-27a₃)`. -/
def deckWitness : CoordinateRing R :=
  (-2 * b R + 18 * b R ^ 2 + 135 * b R ^ 3 - 972 * b R ^ 4 + 729 * b R ^ 5) +
    c R * (-1 + 18 * b R - 486 * b R ^ 3 + 729 * b R ^ 4)

/-- **First divisibility identity**, over an arbitrary base ring. -/
theorem sigmaA3_mul_deckWitness :
    sigmaA3 R * deckWitness R = a3 R ^ 2 * smoothFactor R := by
  rw [sigmaA3, deckWitness, a3_formula, smoothFactor_formula]
  linear_combination (1 + 9 * c R ^ 2 - 81 * c R ^ 3 - 486 * c R ^ 4 - 243 * c R ^ 5 -
      15 * b R - 63 * b R * c R - 486 * b R * c R ^ 2 - 405 * b R * c R ^ 3 +
      243 * b R * c R ^ 4 - 45 * b R ^ 2 + 297 * b R ^ 2 * c R + 567 * b R ^ 2 * c R ^ 2 -
      243 * b R ^ 2 * c R ^ 3 + 324 * b R ^ 3 - 1215 * b R ^ 3 * c R - 243 * b R ^ 4 +
      729 * b R ^ 4 * c R) * coordinate_conic R

/-- **Second divisibility identity**, over an arbitrary base ring. -/
theorem sigmaSmooth_mul_bCube : sigmaSmooth R * b R ^ 3 = a3 R ^ 3 := by
  rw [sigmaSmooth, sigmaA3, a3_formula]
  linear_combination (27 * c R ^ 4 + 27 * b R * c R ^ 2 + 9 * b R ^ 2 - 27 * b R ^ 2 * c R) *
    coordinate_conic R

theorem sigmaA3_isUnit : IsUnit (sigmaA3 R) := by
  have hu : IsUnit (sigmaA3 R * deckWitness R) := by
    rw [sigmaA3_mul_deckWitness]
    exact ((a3_isUnit R).pow 2).mul (smoothFactor_isUnit R)
  exact isUnit_of_mul_isUnit_left hu

theorem sigmaSmooth_isUnit : IsUnit (sigmaSmooth R) := by
  have hu : IsUnit (sigmaSmooth R * b R ^ 3) := by
    rw [sigmaSmooth_mul_bCube]
    exact (a3_isUnit R).pow 3
  exact isUnit_of_mul_isUnit_left hu

/-! ## 4. The involution of the localized coordinate ring -/

/-- The deck substitution, viewed as a map into the localized coordinate
ring. -/
def sigmaToCoordinate : AffineRing R →+* CoordinateRing R :=
  (algebraMap (AffineRing R) (CoordinateRing R)).comp (sigmaAffine R)

@[simp] theorem sigmaToCoordinate_bBase :
    sigmaToCoordinate R (bBase R) = b R + c R := by
  simp [sigmaToCoordinate, b, c]

@[simp] theorem sigmaToCoordinate_cBase : sigmaToCoordinate R (cBase R) = -c R := by
  simp [sigmaToCoordinate, c]

theorem sigmaToCoordinate_denominatorBase :
    sigmaToCoordinate R (denominatorBase R) = -c R * sigmaA3 R * sigmaSmooth R := by
  have hb : sigmaToCoordinate R (bBase R) = b R + c R := sigmaToCoordinate_bBase R
  have hc : sigmaToCoordinate R (cBase R) = -c R := sigmaToCoordinate_cBase R
  simp only [denominatorBase, a3Base, smoothFactorBase, a1Base, map_mul, map_sub,
    map_neg, map_pow, map_ofNat, map_one, hb, hc, sigmaA3, sigmaSmooth]
  ring

theorem sigmaToCoordinate_denominatorBase_isUnit :
    IsUnit (sigmaToCoordinate R (denominatorBase R)) := by
  rw [sigmaToCoordinate_denominatorBase]
  exact (((c_isUnit R).neg).mul (sigmaA3_isUnit R)).mul (sigmaSmooth_isUnit R)

/-- **The integral deck involution of the fine level-three coordinate ring over
an arbitrary base `R`.** -/
def sigmaRingHom : CoordinateRing R →+* CoordinateRing R :=
  IsLocalization.Away.lift (g := sigmaToCoordinate R) (denominatorBase R)
    (sigmaToCoordinate_denominatorBase_isUnit R)

@[simp] theorem sigmaRingHom_algebraMap (x : AffineRing R) :
    sigmaRingHom R (algebraMap (AffineRing R) (CoordinateRing R) x) =
      sigmaToCoordinate R x :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem sigmaRingHom_b : sigmaRingHom R (b R) = b R + c R := by
  change sigmaRingHom R (algebraMap (AffineRing R) (CoordinateRing R) (bBase R)) = _
  rw [sigmaRingHom_algebraMap, sigmaToCoordinate_bBase]

@[simp] theorem sigmaRingHom_c : sigmaRingHom R (c R) = -c R := by
  change sigmaRingHom R (algebraMap (AffineRing R) (CoordinateRing R) (cBase R)) = _
  rw [sigmaRingHom_algebraMap, sigmaToCoordinate_cBase]

/-- **The integral deck transformation is an involution.** -/
theorem sigmaRingHom_sigmaRingHom (x : CoordinateRing R) :
    sigmaRingHom R (sigmaRingHom R x) = x := by
  have hcomp : (sigmaRingHom R).comp (sigmaRingHom R) = RingHom.id (CoordinateRing R) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (denominatorBase R)) ?_
    refine RingHom.ext fun y => ?_
    show sigmaRingHom R (sigmaRingHom R
      (algebraMap (AffineRing R) (CoordinateRing R) y)) =
      algebraMap (AffineRing R) (CoordinateRing R) y
    rw [sigmaRingHom_algebraMap]
    show sigmaRingHom R (algebraMap (AffineRing R) (CoordinateRing R) (sigmaAffine R y)) = _
    rw [sigmaRingHom_algebraMap]
    show algebraMap (AffineRing R) (CoordinateRing R) (sigmaAffine R (sigmaAffine R y)) = _
    rw [sigmaAffine_sigmaAffine]
  exact congrArg (fun g : CoordinateRing R →+* CoordinateRing R => g x) hcomp

/-- The integral deck involution as a ring equivalence. -/
def sigmaEquiv : CoordinateRing R ≃+* CoordinateRing R :=
  RingEquiv.ofRingHom (sigmaRingHom R) (sigmaRingHom R)
    (RingHom.ext fun x => sigmaRingHom_sigmaRingHom R x)
    (RingHom.ext fun x => sigmaRingHom_sigmaRingHom R x)

end Base

/-! ## 5. The generic fibre is the rational deck involution -/

/-- Over `ℚ` the integral deck involution is literally the already formalized
rational deck involution of `StandardModularDeckInvolution`. -/
theorem sigmaRingHom_rat (x : CoordinateRing ℚ) :
    sigmaRingHom ℚ x = StandardModularDeckInvolution.sigmaRingHom x := by
  have hcomp : sigmaRingHom ℚ =
      (StandardModularDeckInvolution.sigmaRingHom :
        StandardModularFineLevelThreeScheme.CoordinateRing →+*
          StandardModularFineLevelThreeScheme.CoordinateRing) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (denominatorBase ℚ)) ?_
    refine RingHom.ext fun y => ?_
    show sigmaRingHom ℚ (algebraMap (AffineRing ℚ) (CoordinateRing ℚ) y) =
      StandardModularDeckInvolution.sigmaRingHom
        (algebraMap (AffineRing ℚ) (CoordinateRing ℚ) y)
    rw [sigmaRingHom_algebraMap]
    rw [show StandardModularDeckInvolution.sigmaRingHom
        (algebraMap (AffineRing ℚ) (CoordinateRing ℚ) y) =
        StandardModularDeckInvolution.sigmaToCoordinate y from
      StandardModularDeckInvolution.sigmaRingHom_algebraMap y]
    rfl
  exact congrArg (fun g : CoordinateRing ℚ →+* CoordinateRing ℚ => g x) hcomp

/-! ## 6. Compatibility with base change -/

section BaseChange

variable (R : Type) [CommRing R] (K : Type) [CommRing K] [Algebra R K]

theorem map_sigmaPoly (f : PolynomialRing R) :
    MvPolynomial.map (algebraMap R K) (sigmaPoly R f) =
      sigmaPoly K (MvPolynomial.map (algebraMap R K) f) := by
  have hcomp :
      (MvPolynomial.map (algebraMap R K)).comp (sigmaPoly R).toRingHom =
        (sigmaPoly K).toRingHom.comp (MvPolynomial.map (algebraMap R K)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sigmaPoly]
    · intro i
      fin_cases i <;>
        simp [sigmaPoly, bPolynomial, cPolynomial]
  exact congrArg (fun g : PolynomialRing R →+* PolynomialRing K => g f) hcomp

theorem affMap_sigmaAffine (x : AffineRing R) :
    affMap R K (sigmaAffine R x) = sigmaAffine K (affMap R K x) := by
  induction x using Quotient.inductionOn with
  | h f =>
    change affMap R K (sigmaAffine R (Ideal.Quotient.mk (levelIdeal R) f)) =
      sigmaAffine K (affMap R K (Ideal.Quotient.mk (levelIdeal R) f))
    rw [sigmaAffine_mk, affMap_mk, affMap_mk, sigmaAffine_mk, map_sigmaPoly]

/-- **The integral deck involution commutes with base change.**  Taking
`R → K` to be the arithmetic base and its fraction field, this says that the
generic fibre of the integral deck automorphism is the deck automorphism of the
generic fibre. -/
theorem coordMap_sigmaRingHom (x : CoordinateRing R) :
    coordMap R K (sigmaRingHom R x) = sigmaRingHom K (coordMap R K x) := by
  have hcomp : (coordMap R K).comp (sigmaRingHom R) =
      (sigmaRingHom K).comp (coordMap R K) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (denominatorBase R)) ?_
    refine RingHom.ext fun y => ?_
    show coordMap R K (sigmaRingHom R
        (algebraMap (AffineRing R) (CoordinateRing R) y)) =
      sigmaRingHom K (coordMap R K (algebraMap (AffineRing R) (CoordinateRing R) y))
    rw [sigmaRingHom_algebraMap]
    have hy : coordMap R K (algebraMap (AffineRing R) (CoordinateRing R) y) =
        algebraMap (AffineRing K) (CoordinateRing K) (affMap R K y) := by
      rw [← RingHom.comp_apply, coordMap_comp]
      rfl
    rw [hy, sigmaRingHom_algebraMap]
    show coordMap R K (algebraMap (AffineRing R) (CoordinateRing R) (sigmaAffine R y)) =
      algebraMap (AffineRing K) (CoordinateRing K) (sigmaAffine K (affMap R K y))
    rw [← RingHom.comp_apply, coordMap_comp, RingHom.comp_apply, affMap_sigmaAffine]
  exact congrArg (fun g : CoordinateRing R →+* CoordinateRing K => g x) hcomp

end BaseChange

end StandardModularIntegralDeckInvolution
end VasiuICM
