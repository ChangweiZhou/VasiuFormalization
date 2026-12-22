import RequestProject.Vasiu.StandardModularFineLevelThreeScheme

/-!
# The actual deck involution of the fine level-three modular cover

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2): the passage from a Hodge-type Shimura
  datum `(G₁,X₁)` to its **adjoint** datum `(G₁^{ad},X₁^{ad})` and the induced
  morphism of Shimura varieties at the image level.
* `Va3_src/Va3_2003.tex`, §3.2.3 and Lemma 6.2.3: the finite-level morphisms
  which the integral canonical model transfer consumes.

The Hodge cover produced at the exact production index is the fine level-three
modular scheme `StandardModularFineLevelThreeScheme.scheme`, an affine
`ℚ`-scheme with coordinate ring

`R = (ℚ[B,C]/(B³-(B+C)³))[1/(C·a₃·(a₁³-27a₃))]`.

Over `ℚ` this scheme is connected but *geometrically* disconnected: its ring of
constants is `ℚ(√-3) = ℚ(ζ₃)`, the two geometric components being the two
values of the Weil pairing of the universal level-three basis.  Passing from
the `GL₂`-datum to the `PGL₂` adjoint datum at the image level kills exactly
this component datum: the adjoint level contains the image of the cover level
together with the elements of determinant a non-square modulo three, and the
covering `cover → adjoint` is the degree-two quotient by the induced deck
transformation.

This module constructs that deck transformation **as an actual ring
automorphism of the actual coordinate ring**:

`σ : R → R,  B ↦ B + C,  C ↦ -C`

(equivalently `B ↦ B`, `B + C ↦ B`, i.e. the swap of the two cube roots
`B³ = (B+C)³`), proves that it is a well-defined `ℚ`-algebra involution of the
localized coordinate ring — the two nontrivial verifications being the explicit
divisibility identities

`σ(a₃) · W = a₃² · (a₁³-27a₃)`  and  `σ(a₁³-27a₃) · B³ = a₃³`

which show that `σ` preserves the inverted locus — and that it is **not** the
identity.  `StandardModularAdjointGenericObject` then takes the invariants and
builds the actual adjoint generic scheme.
-/

noncomputable section

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

namespace VasiuICM
namespace StandardModularDeckInvolution

open StandardModularFineLevelThreeScheme

/-! ## The conic relation in the localized coordinate ring -/

/-- In the localized coordinate ring the level relation `B³ = (B+C)³` becomes
the conic relation `3B² + 3BC + C² = 0`, because `C` is inverted. -/
theorem coordinate_conic : 3 * b ^ 2 + 3 * b * c + c ^ 2 = 0 := by
  have h : c * (3 * b ^ 2 + 3 * b * c + c ^ 2) = 0 := by
    linear_combination -coordinate_relation
  exact (c_isUnit.mul_right_eq_zero).mp h

/-- `B` is a unit of the localized coordinate ring: `B·(-3B-3C) = C²`. -/
theorem b_isUnit : IsUnit b := by
  have h : b * (-3 * b - 3 * c) = c ^ 2 := by linear_combination -coordinate_conic
  have hu : IsUnit (b * (-3 * b - 3 * c)) := by rw [h]; exact c_isUnit.pow 2
  exact isUnit_of_mul_isUnit_left hu

/-! ## The involution on the polynomial and affine rings -/

/-- The deck substitution `B ↦ B + C`, `C ↦ -C` on the ambient polynomial
ring. -/
def sigmaPoly : PolynomialRing →ₐ[ℚ] PolynomialRing :=
  MvPolynomial.aeval fun i => if i = 0 then bPolynomial + cPolynomial else -cPolynomial

@[simp] theorem sigmaPoly_b : sigmaPoly bPolynomial = bPolynomial + cPolynomial := by
  simp [sigmaPoly, bPolynomial]

@[simp] theorem sigmaPoly_c : sigmaPoly cPolynomial = -cPolynomial := by
  simp [sigmaPoly, cPolynomial]

/-- The deck substitution is an involution of the polynomial ring. -/
theorem sigmaPoly_sigmaPoly (f : PolynomialRing) : sigmaPoly (sigmaPoly f) = f := by
  have hcomp : sigmaPoly.comp sigmaPoly = AlgHom.id ℚ PolynomialRing := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;>
      simp [AlgHom.comp_apply, sigmaPoly, bPolynomial, cPolynomial]
  exact congrArg (fun g : PolynomialRing →ₐ[ℚ] PolynomialRing => g f) hcomp

/-- The deck substitution negates the level relation, hence preserves the level
ideal. -/
theorem sigmaPoly_levelRelation : sigmaPoly levelRelation = -levelRelation := by
  simp only [levelRelation, map_sub, map_pow, map_add, sigmaPoly_b, sigmaPoly_c]
  ring

/-- The deck substitution descends to the affine coordinate ring
`ℚ[B,C]/(B³-(B+C)³)`. -/
def sigmaAffine : AffineRing →ₐ[ℚ] AffineRing :=
  Ideal.Quotient.liftₐ levelIdeal
    ((Ideal.Quotient.mkₐ ℚ levelIdeal).comp sigmaPoly) (by
      intro f hf
      rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
      have : sigmaPoly (levelRelation * g) ∈ levelIdeal := by
        rw [map_mul, sigmaPoly_levelRelation]
        exact Ideal.mul_mem_right _ _
          (neg_mem (Ideal.subset_span (Set.mem_singleton _)))
      simpa [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using!
        Ideal.Quotient.eq_zero_iff_mem.mpr this)

@[simp] theorem sigmaAffine_mk (f : PolynomialRing) :
    sigmaAffine (Ideal.Quotient.mk levelIdeal f) =
      Ideal.Quotient.mk levelIdeal (sigmaPoly f) := rfl

@[simp] theorem sigmaAffine_bBase : sigmaAffine bBase = bBase + cBase := by
  simp [bBase, cBase]

@[simp] theorem sigmaAffine_cBase : sigmaAffine cBase = -cBase := by
  simp [cBase]

/-- The deck substitution is an involution of the affine coordinate ring. -/
theorem sigmaAffine_sigmaAffine (x : AffineRing) : sigmaAffine (sigmaAffine x) = x := by
  induction x using Quotient.inductionOn with
  | h f =>
    change sigmaAffine (sigmaAffine (Ideal.Quotient.mk levelIdeal f)) = _
    rw [sigmaAffine_mk, sigmaAffine_mk, sigmaPoly_sigmaPoly]
    rfl

/-! ## The images of the inverted elements -/

/-- The image of `a₃` under the deck substitution. -/
def sigmaA3 : CoordinateRing := 3 * b * c - b - c

/-- The image of the smoothness factor `a₁³ - 27a₃` under the deck
substitution. -/
def sigmaSmooth : CoordinateRing := (-3 * c - 1) ^ 3 - 27 * sigmaA3

/-- The explicit witness of the divisibility `σ(a₃) ∣ a₃²·(a₁³-27a₃)`. -/
def deckWitness : CoordinateRing :=
  (-2 * b + 18 * b ^ 2 + 135 * b ^ 3 - 972 * b ^ 4 + 729 * b ^ 5) +
    c * (-1 + 18 * b - 486 * b ^ 3 + 729 * b ^ 4)

theorem smoothFactor_formula : smoothFactor = (3 * c - 1) ^ 3 - 27 * (-3 * c ^ 2 - b - 3 * b * c) := by
  rw [← a1_cube_sub_27_a3, a1_formula, a3_formula]

/-- **First divisibility identity.**  `σ(a₃)` divides `a₃²·(a₁³-27a₃)` in the
localized coordinate ring, with the explicit cofactor `deckWitness`. -/
theorem sigmaA3_mul_deckWitness : sigmaA3 * deckWitness = a3 ^ 2 * smoothFactor := by
  rw [sigmaA3, deckWitness, a3_formula, smoothFactor_formula]
  linear_combination (1 + 9 * c ^ 2 - 81 * c ^ 3 - 486 * c ^ 4 - 243 * c ^ 5 - 15 * b -
      63 * b * c - 486 * b * c ^ 2 - 405 * b * c ^ 3 + 243 * b * c ^ 4 - 45 * b ^ 2 +
      297 * b ^ 2 * c + 567 * b ^ 2 * c ^ 2 - 243 * b ^ 2 * c ^ 3 + 324 * b ^ 3 -
      1215 * b ^ 3 * c - 243 * b ^ 4 + 729 * b ^ 4 * c) * coordinate_conic

/-- **Second divisibility identity.**  `σ(a₁³-27a₃)·B³ = a₃³`. -/
theorem sigmaSmooth_mul_bCube : sigmaSmooth * b ^ 3 = a3 ^ 3 := by
  rw [sigmaSmooth, sigmaA3, a3_formula]
  linear_combination (27 * c ^ 4 + 27 * b * c ^ 2 + 9 * b ^ 2 - 27 * b ^ 2 * c) *
    coordinate_conic

theorem sigmaA3_isUnit : IsUnit sigmaA3 := by
  have hu : IsUnit (sigmaA3 * deckWitness) := by
    rw [sigmaA3_mul_deckWitness]
    exact (a3_isUnit.pow 2).mul smoothFactor_isUnit
  exact isUnit_of_mul_isUnit_left hu

theorem sigmaSmooth_isUnit : IsUnit sigmaSmooth := by
  have hu : IsUnit (sigmaSmooth * b ^ 3) := by
    rw [sigmaSmooth_mul_bCube]
    exact a3_isUnit.pow 3
  exact isUnit_of_mul_isUnit_left hu

/-! ## The involution of the localized coordinate ring -/

/-- The deck substitution, viewed as a map of the affine ring into the
localized coordinate ring. -/
def sigmaToCoordinate : AffineRing →ₐ[ℚ] CoordinateRing :=
  (IsScalarTower.toAlgHom ℚ AffineRing CoordinateRing).comp sigmaAffine

@[simp] theorem sigmaToCoordinate_bBase : sigmaToCoordinate bBase = b + c := by
  simp [sigmaToCoordinate, b, c]

@[simp] theorem sigmaToCoordinate_cBase : sigmaToCoordinate cBase = -c := by
  simp [sigmaToCoordinate, c]

theorem sigmaToCoordinate_denominatorBase :
    sigmaToCoordinate denominatorBase = -c * sigmaA3 * sigmaSmooth := by
  have hb : sigmaToCoordinate bBase = b + c := sigmaToCoordinate_bBase
  have hc : sigmaToCoordinate cBase = -c := sigmaToCoordinate_cBase
  simp only [denominatorBase, a3Base, smoothFactorBase, a1Base, map_mul, map_sub,
    map_add, map_neg, map_pow, map_ofNat, map_one, hb, hc, sigmaA3, sigmaSmooth]
  ring

theorem sigmaToCoordinate_denominatorBase_isUnit :
    IsUnit (sigmaToCoordinate denominatorBase) := by
  rw [sigmaToCoordinate_denominatorBase]
  exact ((c_isUnit.neg).mul sigmaA3_isUnit).mul sigmaSmooth_isUnit

/-- **The deck involution of the fine level-three coordinate ring**, as a ring
homomorphism obtained from the universal property of the localization. -/
def sigmaRingHom : CoordinateRing →+* CoordinateRing :=
  IsLocalization.Away.lift (g := sigmaToCoordinate.toRingHom) denominatorBase
    sigmaToCoordinate_denominatorBase_isUnit

@[simp] theorem sigmaRingHom_algebraMap (x : AffineRing) :
    sigmaRingHom (algebraMap AffineRing CoordinateRing x) = sigmaToCoordinate x :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem sigmaRingHom_b : sigmaRingHom b = b + c := by
  change sigmaRingHom (algebraMap AffineRing CoordinateRing bBase) = _
  rw [sigmaRingHom_algebraMap, sigmaToCoordinate_bBase]

@[simp] theorem sigmaRingHom_c : sigmaRingHom c = -c := by
  change sigmaRingHom (algebraMap AffineRing CoordinateRing cBase) = _
  rw [sigmaRingHom_algebraMap, sigmaToCoordinate_cBase]

/-- **The deck transformation is an involution.** -/
theorem sigmaRingHom_sigmaRingHom (x : CoordinateRing) :
    sigmaRingHom (sigmaRingHom x) = x := by
  have hcomp : sigmaRingHom.comp sigmaRingHom = RingHom.id CoordinateRing := by
    refine IsLocalization.ringHom_ext (Submonoid.powers denominatorBase) ?_
    refine RingHom.ext fun y => ?_
    show sigmaRingHom (sigmaRingHom (algebraMap AffineRing CoordinateRing y)) =
      algebraMap AffineRing CoordinateRing y
    rw [sigmaRingHom_algebraMap]
    show sigmaRingHom (algebraMap AffineRing CoordinateRing (sigmaAffine y)) = _
    rw [sigmaRingHom_algebraMap]
    show algebraMap AffineRing CoordinateRing (sigmaAffine (sigmaAffine y)) = _
    rw [sigmaAffine_sigmaAffine]
  exact congrArg (fun g : CoordinateRing →+* CoordinateRing => g x) hcomp

/-- The deck involution as a `ℚ`-algebra homomorphism. -/
def sigmaAlg : CoordinateRing →ₐ[ℚ] CoordinateRing where
  toRingHom := sigmaRingHom
  commutes' := fun r => by
    have h1 : sigmaRingHom (algebraMap AffineRing CoordinateRing (algebraMap ℚ AffineRing r))
        = algebraMap ℚ CoordinateRing r := by
      rw [sigmaRingHom_algebraMap]
      exact sigmaToCoordinate.commutes r
    have h2 : algebraMap ℚ CoordinateRing r =
        algebraMap AffineRing CoordinateRing (algebraMap ℚ AffineRing r) :=
      IsScalarTower.algebraMap_apply ℚ AffineRing CoordinateRing r
    conv_lhs => rw [h2]
    exact h1

@[simp] theorem sigmaAlg_apply (x : CoordinateRing) : sigmaAlg x = sigmaRingHom x := rfl

/-- The deck involution as a `ℚ`-algebra equivalence: the actual deck group of
the covering is the order-two group it generates. -/
def sigmaEquiv : CoordinateRing ≃ₐ[ℚ] CoordinateRing :=
  AlgEquiv.ofAlgHom sigmaAlg sigmaAlg
    (AlgHom.ext fun x => sigmaRingHom_sigmaRingHom x)
    (AlgHom.ext fun x => sigmaRingHom_sigmaRingHom x)

@[simp] theorem sigmaEquiv_apply (x : CoordinateRing) : sigmaEquiv x = sigmaRingHom x := rfl

/-- **The deck transformation is nontrivial**: it negates the coordinate `C`,
which is a unit, so it is not the identity.  This is what makes the adjoint
object an actual quotient and not the cover itself. -/
theorem sigmaRingHom_ne_id : sigmaRingHom ≠ RingHom.id CoordinateRing := by
  intro h
  have hc : (-c : CoordinateRing) = c := by
    have hcc := congrArg (fun g : CoordinateRing →+* CoordinateRing => g c) h
    simpa using! hcc
  have htwo : IsUnit (2 : CoordinateRing) := by
    have h2 : algebraMap ℚ CoordinateRing 2 = (2 : CoordinateRing) :=
      map_ofNat (algebraMap ℚ CoordinateRing) 2
    have hu : IsUnit (algebraMap ℚ CoordinateRing (2 : ℚ)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (algebraMap ℚ CoordinateRing)
    rwa [h2] at hu
  have h2c : (2 : CoordinateRing) * c = 0 := by linear_combination -hc
  exact c_isUnit.ne_zero (htwo.mul_right_eq_zero.mp h2c)

/-- The order of the deck transformation in the automorphism group of the
cover is exactly two: the deck group of the covering `cover → adjoint` at the
production levels is `ℤ/2`, matching the order of the kernel `μ₂` of the
central isogeny `SL₂ → PGL₂` carried by the adjoint datum. -/
theorem orderOf_sigmaEquiv : orderOf sigmaEquiv = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : sigmaEquiv ^ 2 = 1 := by
    ext x
    have hx := sigmaRingHom_sigmaRingHom x
    simpa [pow_two] using! hx
  have hne : sigmaEquiv ≠ 1 := by
    intro hone
    refine sigmaRingHom_ne_id (RingHom.ext fun x => ?_)
    have hx := congrArg (fun g : CoordinateRing ≃ₐ[ℚ] CoordinateRing => g x) hone
    simpa using! hx
  exact orderOf_eq_prime hpow hne

end StandardModularDeckInvolution
end VasiuICM
