import RequestProject.Vasiu.StandardModularIntegralUniversalCurve
import Mathlib.Tactic.FinCases

/-!
# Points of the original level-three coordinate presentation

The existing quotient and localization represent pairs `(B,C)` satisfying the
cubic relation and the invertibility of the original denominator.  This is the
universal property of that explicit algebra, over any commutative base ring.
The evaluation map is constructed by polynomial evaluation, passage to the
quotient, and the universal property of localization away from the denominator.
-/

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM
namespace StandardModularIntegralLevelThree

/-- A point of the original level-three presentation over a commutative ring. -/
structure CoordinatePoint (T : Type*) [CommRing T] where
  b : T
  c : T
  relation : b ^ 3 = (b + c) ^ 3
  denominator_isUnit :
    IsUnit (c * (-3 * c ^ 2 - b - 3 * b * c) *
      ((3 * c - 1) ^ 3 - 27 * (-3 * c ^ 2 - b - 3 * b * c)))

namespace CoordinatePoint

variable {T U : Type*} [CommRing T] [CommRing U]

@[ext] theorem ext {p q : CoordinatePoint T} (hb : p.b = q.b) (hc : p.c = q.c) :
    p = q := by
  cases p
  cases q
  cases hb
  cases hc
  rfl

/-- Apply a ring homomorphism to the two coordinates. -/
def map (f : T →+* U) (p : CoordinatePoint T) : CoordinatePoint U where
  b := f p.b
  c := f p.c
  relation := by
    simpa only [map_pow, map_add] using! congrArg f p.relation
  denominator_isUnit := by
    simpa only [map_mul, map_sub, map_pow, map_neg, map_ofNat, map_one] using!
      p.denominator_isUnit.map f

@[simp] theorem map_b (f : T →+* U) (p : CoordinatePoint T) :
    (p.map f).b = f p.b := rfl

@[simp] theorem map_c (f : T →+* U) (p : CoordinatePoint T) :
    (p.map f).c = f p.c := rfl

end CoordinatePoint

section Evaluation

variable (R : Type) [CommRing R] {T : Type*} [CommRing T] [Algebra R T]

/-- Evaluation at the two proposed coordinates in the ambient polynomial ring. -/
def coordinatePointPolynomialEval (p : CoordinatePoint T) : PolynomialRing R →ₐ[R] T :=
  MvPolynomial.aeval fun i => if i = 0 then p.b else p.c

theorem coordinatePointPolynomialEval_levelRelation (p : CoordinatePoint T) :
    coordinatePointPolynomialEval R p (levelRelation R) = 0 := by
  simp only [coordinatePointPolynomialEval, levelRelation, bPolynomial, cPolynomial,
    map_sub, map_pow, map_add, MvPolynomial.aeval_X, if_pos, if_neg
      (by decide : (1 : Fin 2) ≠ 0)]
  exact sub_eq_zero.mpr p.relation

/-- Polynomial evaluation descends through the actual defining ideal. -/
def coordinatePointAffineEval (p : CoordinatePoint T) : AffineRing R →ₐ[R] T :=
  Ideal.Quotient.liftₐ (levelIdeal R) (coordinatePointPolynomialEval R p) (by
    intro f hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    simp [coordinatePointPolynomialEval_levelRelation])

@[simp] theorem coordinatePointAffineEval_bBase (p : CoordinatePoint T) :
    coordinatePointAffineEval R p (bBase R) = p.b := by
  simp [coordinatePointAffineEval, bBase, coordinatePointPolynomialEval, bPolynomial]

@[simp] theorem coordinatePointAffineEval_cBase (p : CoordinatePoint T) :
    coordinatePointAffineEval R p (cBase R) = p.c := by
  simp [coordinatePointAffineEval, cBase, coordinatePointPolynomialEval, cPolynomial]

theorem coordinatePointAffineEval_denominatorBase (p : CoordinatePoint T) :
    coordinatePointAffineEval R p (denominatorBase R) =
      p.c * (-3 * p.c ^ 2 - p.b - 3 * p.b * p.c) *
        ((3 * p.c - 1) ^ 3 - 27 * (-3 * p.c ^ 2 - p.b - 3 * p.b * p.c)) := by
  simp only [denominatorBase, smoothFactorBase, a1Base, a3Base,
    map_mul, map_sub, map_pow, map_neg, map_ofNat, map_one,
    coordinatePointAffineEval_bBase, coordinatePointAffineEval_cBase]

theorem coordinatePointAffineEval_denominator_isUnit (p : CoordinatePoint T) :
    IsUnit (coordinatePointAffineEval R p (denominatorBase R)) := by
  rw [coordinatePointAffineEval_denominatorBase]
  exact p.denominator_isUnit

/-- The algebra map from the actual localized coordinate ring determined by a point. -/
def coordinatePointEval (p : CoordinatePoint T) : CoordinateRing R →ₐ[R] T where
  __ := IsLocalization.Away.lift (denominatorBase R)
    (coordinatePointAffineEval_denominator_isUnit R p)
  commutes' r := by
    change IsLocalization.Away.lift (denominatorBase R)
      (coordinatePointAffineEval_denominator_isUnit R p)
      (algebraMap R (CoordinateRing R) r) = algebraMap R T r
    rw [IsScalarTower.algebraMap_apply R (AffineRing R) (CoordinateRing R),
      IsLocalization.Away.lift_eq]
    exact (coordinatePointAffineEval R p).commutes r

@[simp] theorem coordinatePointEval_affine (p : CoordinatePoint T) (a : AffineRing R) :
    coordinatePointEval R p (algebraMap (AffineRing R) (CoordinateRing R) a) =
      coordinatePointAffineEval R p a :=
  IsLocalization.Away.lift_eq (denominatorBase R)
    (coordinatePointAffineEval_denominator_isUnit R p) a

@[simp] theorem coordinatePointEval_bCoord (p : CoordinatePoint T) :
    coordinatePointEval R p (bCoord R) = p.b := by
  simp [bCoord]

@[simp] theorem coordinatePointEval_cCoord (p : CoordinatePoint T) :
    coordinatePointEval R p (cCoord R) = p.c := by
  simp [cCoord]

/-- Algebra maps out of the actual coordinate ring are determined by `B` and `C`. -/
@[ext] theorem coordinateAlgHom_ext {f g : CoordinateRing R →ₐ[R] T}
    (hb : f (bCoord R) = g (bCoord R)) (hc : f (cCoord R) = g (cCoord R)) :
    f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (denominatorBase R))
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hb
  · exact hc

/-- The evaluation map is the unique algebra map with the prescribed coordinate images. -/
theorem coordinatePointEval_unique (p : CoordinatePoint T)
    (f : CoordinateRing R →ₐ[R] T)
    (hb : f (bCoord R) = p.b) (hc : f (cCoord R) = p.c) :
    f = coordinatePointEval R p := by
  apply coordinateAlgHom_ext R
  · simpa only [coordinatePointEval_bCoord] using! hb
  · simpa only [coordinatePointEval_cCoord] using! hc

/-- Extract the two coordinates of an algebra map. -/
def coordinatePointOfAlgHom (f : CoordinateRing R →ₐ[R] T) : CoordinatePoint T where
  b := f (bCoord R)
  c := f (cCoord R)
  relation := by
    simpa only [map_pow, map_add] using! congrArg f (coord_relation R)
  denominator_isUnit := by
    simpa only [denominatorBase, smoothFactorBase, a1Base, a3Base, bCoord, cCoord,
      map_mul, map_sub, map_pow, map_neg, map_ofNat, map_one] using
      (denominator_isUnit R).map f

@[simp] theorem coordinatePointOfAlgHom_b (f : CoordinateRing R →ₐ[R] T) :
    (coordinatePointOfAlgHom R f).b = f (bCoord R) := rfl

@[simp] theorem coordinatePointOfAlgHom_c (f : CoordinateRing R →ₐ[R] T) :
    (coordinatePointOfAlgHom R f).c = f (cCoord R) := rfl

/-- The original quotient-localization presentation represents exactly its coordinate points. -/
def coordinatePointEquiv : (CoordinateRing R →ₐ[R] T) ≃ CoordinatePoint T where
  toFun := coordinatePointOfAlgHom R
  invFun := coordinatePointEval R
  left_inv f := by
    apply coordinateAlgHom_ext R <;> simp
  right_inv p := by
    apply CoordinatePoint.ext <;> simp

/-- A coordinate pair has exactly one algebra map realizing it. -/
theorem existsUnique_coordinatePointEval (p : CoordinatePoint T) :
    ∃! f : CoordinateRing R →ₐ[R] T,
      f (bCoord R) = p.b ∧ f (cCoord R) = p.c := by
  refine ⟨coordinatePointEval R p, ⟨coordinatePointEval_bCoord R p,
    coordinatePointEval_cCoord R p⟩, ?_⟩
  intro f hf
  exact coordinatePointEval_unique R p f hf.1 hf.2

section Naturality

variable {U : Type*} [CommRing U] [Algebra R U]

/-- Evaluating a mapped point agrees with composing the evaluation algebra map. -/
theorem coordinatePointEval_map (f : T →ₐ[R] U) (p : CoordinatePoint T) :
    coordinatePointEval R (p.map f.toRingHom) = f.comp (coordinatePointEval R p) := by
  apply coordinateAlgHom_ext R <;> simp

/-- Extracting coordinates commutes with postcomposition by an algebra map. -/
theorem coordinatePointOfAlgHom_comp (f : T →ₐ[R] U)
    (g : CoordinateRing R →ₐ[R] T) :
    coordinatePointOfAlgHom R (f.comp g) = (coordinatePointOfAlgHom R g).map f.toRingHom := by
  apply CoordinatePoint.ext <;> rfl

end Naturality
end Evaluation

end StandardModularIntegralLevelThree
end VasiuICM

#print axioms VasiuICM.StandardModularIntegralLevelThree.coordinatePointEquiv
#print axioms VasiuICM.StandardModularIntegralLevelThree.coordinatePointEval_map
