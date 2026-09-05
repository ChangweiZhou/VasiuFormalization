import RequestProject.Vasiu.StandardModularFineLevelThreeModuliEquivalence
import RequestProject.Verified.ZariskiAwayDescent

/-!
# Zariski descent for the fine level-three moduli problem

`StandardModularFineLevelThreeModuliEquivalence` identifies, for every
`ℚ`-algebra `A`, the marked level-three families over `A` up to isomorphism with
the `A`-points of the fixed fine level-three scheme.  This module proves that
both sides are **Zariski sheaves on affines** and that the identification is
compatible with gluing:

* `ringParamPoint`: a point of the fixed scheme is *constructed* from a pair of ring
  elements satisfying the level-three relation with invertible normalizing
  denominator (the converse of `classify_b` / `classify_c`);
* `existsUnique_glue_point`: a family of points of the fixed scheme over a
  Zariski cover `R[1/a]`, `a ∈ s`, agreeing on the overlaps `R[1/ab]`, comes
  from a unique point over the base;
* `exists_markedLevelThree_glue`: a family of marked level-three families over
  a Zariski cover which are isomorphic on overlaps is, up to isomorphism, the
  restriction of a marked level-three family over the base;
* `markedIso_of_localIso`: two marked families over the base which become
  isomorphic on a Zariski cover are isomorphic — and the isomorphism is then
  unique, by the rigidity theorem `markedIso_variableChange_unique` of
  `RequestProject/Vasiu/StandardModularFineLevelThreeDescent.lean`.

The invertibility of the normalizing denominator is treated over an arbitrary
commutative ring: no division and no field hypothesis appears anywhere, and the
local-to-global step for it is
`ZariskiAwayDescent.isUnit_of_span_eq_top_of_isUnit_away`.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open LevelThreeNormalForm WeierstrassCurve

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

/-! ## A point of the fixed scheme built from a pair of parameters -/

section Params

variable {A : Type*} [CommRing A] [Algebra ℚ A] (beta gamma : A)

/-- The value of `a₃` at a pair of parameters. -/
def ringParamA3 : A := -3 * gamma ^ 2 - beta - 3 * beta * gamma

/-- The value of the smoothness factor `a₁³ - 27a₃` at a pair of parameters. -/
def ringParamSmoothFactor : A := (3 * gamma - 1) ^ 3 - 27 * ringParamA3 beta gamma

/-- The value of the normalizing denominator `C · a₃ · (a₁³ - 27a₃)` at a pair of
parameters. -/
def ringParamDenominator : A := gamma * ringParamA3 beta gamma * ringParamSmoothFactor beta gamma

/-- Evaluation of the polynomial ring at a pair of parameters. -/
def ringParamPoly : PolynomialRing →ₐ[ℚ] A :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then beta else gamma

@[simp] theorem ringParamPoly_b : ringParamPoly beta gamma bPolynomial = beta := by
  simp [ringParamPoly, bPolynomial]

@[simp] theorem ringParamPoly_c : ringParamPoly beta gamma cPolynomial = gamma := by
  simp [ringParamPoly, cPolynomial, (by decide : (1 : Fin 2) ≠ 0)]

theorem ringParamPoly_levelRelation (hrel : beta ^ 3 = (beta + gamma) ^ 3) :
    ringParamPoly beta gamma levelRelation = 0 := by
  simp only [levelRelation, map_sub, map_pow, map_add, ringParamPoly_b, ringParamPoly_c]
  rw [hrel]
  ring

/-- The induced map on the affine quotient ring. -/
def ringParamAffine (hrel : beta ^ 3 = (beta + gamma) ^ 3) : AffineRing →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ levelIdeal (ringParamPoly beta gamma) (by
    intro f hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    simp [ringParamPoly_levelRelation beta gamma hrel])

variable {beta gamma}

@[simp] theorem ringParamAffine_bBase (hrel : beta ^ 3 = (beta + gamma) ^ 3) :
    ringParamAffine beta gamma hrel bBase = beta := by
  simp [ringParamAffine, bBase]

@[simp] theorem ringParamAffine_cBase (hrel : beta ^ 3 = (beta + gamma) ^ 3) :
    ringParamAffine beta gamma hrel cBase = gamma := by
  simp [ringParamAffine, cBase]

theorem ringParamAffine_denominatorBase (hrel : beta ^ 3 = (beta + gamma) ^ 3) :
    ringParamAffine beta gamma hrel denominatorBase = ringParamDenominator beta gamma := by
  simp only [denominatorBase, a3Base, smoothFactorBase, a1Base, map_mul, map_sub, map_neg,
    map_pow, map_ofNat, map_one, ringParamAffine_bBase, ringParamAffine_cBase, ringParamDenominator,
    ringParamSmoothFactor, ringParamA3]

/-- The normalizing denominator is invertible in the affine quotient ring at an
admissible pair of parameters. -/
theorem ringParamAffine_denominatorBase_isUnit (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hden : IsUnit (ringParamDenominator beta gamma)) :
    IsUnit ((ringParamAffine beta gamma hrel).toRingHom denominatorBase) := by
  rw [show (ringParamAffine beta gamma hrel).toRingHom denominatorBase
      = ringParamDenominator beta gamma from ringParamAffine_denominatorBase hrel]
  exact hden

/-- **A point of the fixed fine level-three scheme, constructed from a pair of
parameters.**  Any pair of ring elements satisfying the level-three relation
`B³ = (B + C)³` and with invertible normalizing denominator defines a
`ℚ`-algebra map out of the fine level-three coordinate ring. -/
def ringParamPoint (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hden : IsUnit (ringParamDenominator beta gamma)) :
    CoordinateRing →ₐ[ℚ] A :=
  RingHom.toRatAlgHom
    (IsLocalization.Away.lift (S := CoordinateRing) denominatorBase
      (g := (ringParamAffine beta gamma hrel).toRingHom)
      (ringParamAffine_denominatorBase_isUnit hrel hden))

theorem ringParamPoint_algebraMap (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hden : IsUnit (ringParamDenominator beta gamma)) (z : AffineRing) :
    ringParamPoint hrel hden (algebraMap AffineRing CoordinateRing z)
      = ringParamAffine beta gamma hrel z :=
  IsLocalization.Away.lift_eq denominatorBase
    (ringParamAffine_denominatorBase_isUnit hrel hden) z

@[simp] theorem ringParamPoint_b (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hden : IsUnit (ringParamDenominator beta gamma)) : ringParamPoint hrel hden b = beta := by
  rw [b, ringParamPoint_algebraMap, ringParamAffine_bBase]

@[simp] theorem ringParamPoint_c (hrel : beta ^ 3 = (beta + gamma) ^ 3)
    (hden : IsUnit (ringParamDenominator beta gamma)) : ringParamPoint hrel hden c = gamma := by
  rw [c, ringParamPoint_algebraMap, ringParamAffine_cBase]

end Params

/-! ## The parameters of an arbitrary point -/

section PointParams

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem point_rel (psi : CoordinateRing →ₐ[ℚ] A) : psi b ^ 3 = (psi b + psi c) ^ 3 := by
  rw [← map_pow, ← map_add, ← map_pow, coordinate_relation]

theorem point_ringParamDenominator (psi : CoordinateRing →ₐ[ℚ] A) :
    ringParamDenominator (psi b) (psi c) = psi (c * a3 * smoothFactor) := by
  simp only [map_mul, ringParamDenominator, ringParamA3, ringParamSmoothFactor]
  have h3 : psi a3 = -3 * psi c ^ 2 - psi b - 3 * psi b * psi c := by
    rw [a3_formula]; push_cast [map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  have hs : psi smoothFactor = (3 * psi c - 1) ^ 3
      - 27 * (-3 * psi c ^ 2 - psi b - 3 * psi b * psi c) := by
    rw [← a1_cube_sub_27_a3, map_sub, map_pow, map_mul, a1_formula, h3]
    push_cast [map_sub, map_mul, map_ofNat, map_one]
    ring
  rw [h3, hs]

theorem point_paramDen_isUnit (psi : CoordinateRing →ₐ[ℚ] A) :
    IsUnit (ringParamDenominator (psi b) (psi c)) := by
  rw [point_ringParamDenominator psi]
  exact ((c_isUnit.mul a3_isUnit).mul smoothFactor_isUnit).map psi

/-- Every point of the fixed scheme is the point built from its own two
parameters. -/
theorem ringParamPoint_self (psi : CoordinateRing →ₐ[ℚ] A) :
    ringParamPoint (point_rel psi) (point_paramDen_isUnit psi) = psi :=
  coordinateRing_algHom_ext _ _ (by rw [ringParamPoint_b]) (by rw [ringParamPoint_c])

end PointParams

/-! ## Zariski gluing of points of the fixed scheme -/

section Glue

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The transition map of a Zariski cover, as a `ℚ`-algebra map. -/
def awayToAwayRightₐ (x y : A) :
    Localization.Away x →ₐ[ℚ] Localization.Away (x * y) :=
  RingHom.toRatAlgHom
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away x)
      (P := Localization.Away (x * y)) x y)

/-- The other transition map of a Zariski cover, as a `ℚ`-algebra map. -/
def awayToAwayLeftₐ (x y : A) :
    Localization.Away x →ₐ[ℚ] Localization.Away (y * x) :=
  RingHom.toRatAlgHom
    (IsLocalization.Away.awayToAwayLeft (S := Localization.Away x)
      (P := Localization.Away (y * x)) x y)

/-- The restriction map of a Zariski cover, as a `ℚ`-algebra map. -/
def toAwayₐ (x : A) : A →ₐ[ℚ] Localization.Away x :=
  IsScalarTower.toAlgHom ℚ A (Localization.Away x)

@[simp] theorem toAwayₐ_apply (x z : A) :
    toAwayₐ x z = algebraMap A (Localization.Away x) z := rfl

@[simp] theorem awayToAwayRightₐ_apply (x y : A) (z : Localization.Away x) :
    awayToAwayRightₐ x y z
      = IsLocalization.Away.awayToAwayRight (S := Localization.Away x)
          (P := Localization.Away (x * y)) x y z := rfl

@[simp] theorem awayToAwayLeftₐ_apply (x y : A) (z : Localization.Away x) :
    awayToAwayLeftₐ x y z
      = IsLocalization.Away.awayToAwayLeft (S := Localization.Away x)
          (P := Localization.Away (y * x)) x y z := rfl

/-- **The points of the fixed fine level-three scheme form a Zariski sheaf.**
Given a family of elements of `A` generating the unit ideal and points of the
fixed scheme over each localization `A[1/a]` which agree on the overlaps
`A[1/ab]`, there is a unique point over `A` restricting to all of them. -/
theorem existsUnique_glue_point (s : Set A) (hs : Ideal.span s = ⊤)
    (psi : ∀ a : s, CoordinateRing →ₐ[ℚ] Localization.Away (a : A))
    (hcompat : ∀ a d : s, (awayToAwayRightₐ (a : A) (d : A)).comp (psi a)
      = (awayToAwayLeftₐ (d : A) (a : A)).comp (psi d)) :
    ∃! chi : CoordinateRing →ₐ[ℚ] A, ∀ a : s, (toAwayₐ (a : A)).comp chi = psi a := by
  classical
  -- glue the two parameters
  have hglue : ∀ z : CoordinateRing, ∃! r : A,
      ∀ a : s, algebraMap A (Localization.Away (a : A)) r = psi a z := by
    intro z
    refine Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs
      (fun a => psi a z) ?_
    intro a d
    exact congrArg (fun f : CoordinateRing →ₐ[ℚ] Localization.Away ((a : A) * (d : A)) => f z)
      (hcompat a d)
  obtain ⟨beta, hbeta, -⟩ := hglue b
  obtain ⟨gamma, hgamma, -⟩ := hglue c
  have hinj := Localization.algebraMap_injective_of_span_eq_top s hs
  -- the level relation holds globally
  have hrel : beta ^ 3 = (beta + gamma) ^ 3 := by
    refine hinj ?_
    funext a
    have h1 : algebraMap A (Localization.Away (a : A)) (beta ^ 3) = psi a b ^ 3 := by
      rw [map_pow, hbeta]
    have h2 : algebraMap A (Localization.Away (a : A)) ((beta + gamma) ^ 3)
        = (psi a b + psi a c) ^ 3 := by
      rw [map_pow, map_add, hbeta, hgamma]
    show algebraMap A (∀ a : s, Localization.Away (a : A)) (beta ^ 3) a = _
    show algebraMap A (Localization.Away (a : A)) (beta ^ 3)
      = algebraMap A (Localization.Away (a : A)) ((beta + gamma) ^ 3)
    rw [h1, h2, point_rel (psi a)]
  -- the normalizing denominator is invertible globally
  have hden : IsUnit (ringParamDenominator beta gamma) := by
    refine ZariskiAwayDescent.isUnit_of_span_eq_top_of_isUnit_away s hs _ ?_
    intro a
    have himg : algebraMap A (Localization.Away (a : A)) (ringParamDenominator beta gamma)
        = ringParamDenominator (psi a b) (psi a c) := by
      simp only [ringParamDenominator, ringParamA3, ringParamSmoothFactor, map_mul, map_sub,
        map_neg, map_pow, map_ofNat, map_one, hbeta, hgamma]
    rw [himg]
    exact point_paramDen_isUnit (psi a)
  refine ⟨ringParamPoint hrel hden, ?_, ?_⟩
  · intro a
    refine coordinateRing_algHom_ext _ _ ?_ ?_
    · show algebraMap A (Localization.Away (a : A)) (ringParamPoint hrel hden b) = psi a b
      rw [ringParamPoint_b, hbeta]
    · show algebraMap A (Localization.Away (a : A)) (ringParamPoint hrel hden c) = psi a c
      rw [ringParamPoint_c, hgamma]
  · intro chi hchi
    refine coordinateRing_algHom_ext _ _ ?_ ?_
    · rw [ringParamPoint_b]
      refine hinj ?_
      funext a
      show algebraMap A (Localization.Away (a : A)) (chi b)
        = algebraMap A (Localization.Away (a : A)) beta
      rw [hbeta]
      exact congrArg (fun f : CoordinateRing →ₐ[ℚ] Localization.Away (a : A) => f b) (hchi a)
    · rw [ringParamPoint_c]
      refine hinj ?_
      funext a
      show algebraMap A (Localization.Away (a : A)) (chi c)
        = algebraMap A (Localization.Away (a : A)) gamma
      rw [hgamma]
      exact congrArg (fun f : CoordinateRing →ₐ[ℚ] Localization.Away (a : A) => f c) (hchi a)

/-! ## Zariski descent of marked level-three families -/

/-- **Two marked families that are locally isomorphic are isomorphic.**  If the
base changes of `M` and `M'` to every member of a Zariski cover are isomorphic
marked families, then `M` and `M'` are isomorphic over the base — and by
`MarkedIso.witness_unique` the isomorphism is unique. -/
theorem markedIso_of_localIso (s : Set A) (hs : Ideal.span s = ⊤)
    {M M' : MarkedLevelThree A}
    (h : ∀ a : s, MarkedIso (M.mapData (algebraMap A (Localization.Away (a : A))))
      (M'.mapData (algebraMap A (Localization.Away (a : A))))) :
    MarkedIso M M' := by
  have hnat : ∀ (a : s) (N : MarkedLevelThree A),
      classify (N.mapData (algebraMap A (Localization.Away (a : A))))
        = (toAwayₐ (a : A)).comp (classify N) :=
    fun a N => classify_mapData N (toAwayₐ (a : A))
  refine markedIso_of_classify_eq (coordinateRing_algHom_ext _ _ ?_ ?_) <;>
  · refine Localization.algebraMap_injective_of_span_eq_top s hs ?_
    funext a
    have hcl := classify_eq_of_markedIso (h a)
    rw [hnat a M, hnat a M'] at hcl
    first
      | exact congrArg (fun f : CoordinateRing →ₐ[ℚ] Localization.Away (a : A) => f b) hcl
      | exact congrArg (fun f : CoordinateRing →ₐ[ℚ] Localization.Away (a : A) => f c) hcl

/-- **Zariski descent of marked level-three families.**  A family of marked
level-three families over a Zariski cover of `A`, pairwise isomorphic on the
overlaps, is the restriction of a marked level-three family over `A`; the
descended family is unique up to a unique isomorphism of marked families. -/
theorem exists_markedLevelThree_glue (s : Set A) (hs : Ideal.span s = ⊤)
    (M : ∀ a : s, MarkedLevelThree (Localization.Away (a : A)))
    (hcompat : ∀ a d : s,
      MarkedIso ((M a).mapData (IsLocalization.Away.awayToAwayRight
          (S := Localization.Away (a : A)) (P := Localization.Away ((a : A) * (d : A)))
          (a : A) (d : A)))
        ((M d).mapData (IsLocalization.Away.awayToAwayLeft
          (S := Localization.Away (d : A)) (P := Localization.Away ((a : A) * (d : A)))
          (d : A) (a : A)))) :
    ∃ N : MarkedLevelThree A, ∀ a : s,
      MarkedIso (N.mapData (algebraMap A (Localization.Away (a : A)))) (M a) := by
  have hcl : ∀ a d : s,
      (awayToAwayRightₐ (a : A) (d : A)).comp (classify (M a))
        = (awayToAwayLeftₐ (d : A) (a : A)).comp (classify (M d)) := by
    intro a d
    have h := classify_eq_of_markedIso (hcompat a d)
    have e1 : classify ((M a).mapData (IsLocalization.Away.awayToAwayRight
          (S := Localization.Away (a : A)) (P := Localization.Away ((a : A) * (d : A)))
          (a : A) (d : A)))
        = (awayToAwayRightₐ (a : A) (d : A)).comp (classify (M a)) :=
      classify_mapData (M a) (awayToAwayRightₐ (a : A) (d : A))
    have e2 : classify ((M d).mapData (IsLocalization.Away.awayToAwayLeft
          (S := Localization.Away (d : A)) (P := Localization.Away ((a : A) * (d : A)))
          (d : A) (a : A)))
        = (awayToAwayLeftₐ (d : A) (a : A)).comp (classify (M d)) :=
      classify_mapData (M d) (awayToAwayLeftₐ (d : A) (a : A))
    rwa [e1, e2] at h
  obtain ⟨chi, hchi, -⟩ := existsUnique_glue_point s hs (fun a => classify (M a)) hcl
  refine ⟨universalMarked.mapData (chi : CoordinateRing →+* A), ?_⟩
  intro a
  refine markedIso_of_classify_eq ?_
  have e : (universalMarked.mapData (chi : CoordinateRing →+* A)).mapData
        (algebraMap A (Localization.Away (a : A)))
      = universalMarked.mapData
        ((((toAwayₐ (a : A)).comp chi : CoordinateRing →ₐ[ℚ] Localization.Away (a : A)))
          : CoordinateRing →+* Localization.Away (a : A)) := rfl
  rw [e, classify_universalMarked_mapData]
  exact hchi a

end Glue

end

end StandardModularFineLevelThreeScheme
end VasiuICM
