import RequestProject.Vasiu.StandardModularLevelThreeNormalAlgebra
import Mathlib.Tactic.FinCases

/-!
# The direct universal property of the normalized coordinate algebra

Polynomial evaluation at `(a,d)` descends through the reduced relation and
then extends over the explicitly inverted denominator. This constructs the
universal property directly from the normalized quotient-localization
presentation, independently of the original `B,C` representation theorem.
-/

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM.StandardModularIntegralLevelThree

open StandardModularLevelThreeNormalInverse

variable (R : Type) [CommRing R]
variable {T : Type*} [CommRing T] [Algebra R T]

def normalAlgebraPolynomialEval (p : Parameters T) : NormalPolynomialRing R →ₐ[R] T :=
  MvPolynomial.aeval fun i => if i = 0 then p.a else p.d

theorem normalAlgebraPolynomialEval_relation (p : Parameters T) :
    normalAlgebraPolynomialEval R p (normalLevelRelation R) = 0 := by
  simpa only [normalAlgebraPolynomialEval, normalLevelRelation, normalRelation,
    normalAPolynomial, normalDPolynomial, map_add, map_sub, map_mul, map_pow,
    map_ofNat, MvPolynomial.aeval_X, if_pos, if_neg
      (by decide : (1 : Fin 2) ≠ 0)] using p.level_relation

/-- Evaluation on the actual normalized quotient by the principal ideal `(F)`. -/
def normalAlgebraAffineEval (p : Parameters T) : NormalAffineRing R →ₐ[R] T :=
  Ideal.Quotient.liftₐ (normalLevelIdeal R) (normalAlgebraPolynomialEval R p) (by
    intro f hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    simp [normalAlgebraPolynomialEval_relation])

@[simp] theorem normalAlgebraAffineEval_aBase (p : Parameters T) :
    normalAlgebraAffineEval R p (normalABase R) = p.a := by
  simp [normalAlgebraAffineEval, normalABase, normalAlgebraPolynomialEval,
    normalAPolynomial]

@[simp] theorem normalAlgebraAffineEval_dBase (p : Parameters T) :
    normalAlgebraAffineEval R p (normalDBase R) = p.d := by
  simp [normalAlgebraAffineEval, normalDBase, normalAlgebraPolynomialEval,
    normalDPolynomial]

@[simp] theorem normalAlgebraAffineEval_bBase (p : Parameters T) :
    normalAlgebraAffineEval R p (normalBBase R) = p.b := by
  simp only [normalBBase, map_mul, map_sub, map_one,
    normalAlgebraAffineEval_aBase, normalAlgebraAffineEval_dBase]
  exact p.b_formula.symm

theorem normalAlgebraAffineEval_denominator (p : Parameters T) :
    normalAlgebraAffineEval R p (normalDenominatorBase R) =
      p.d * p.b * (p.a ^ 3 - 27 * p.b) := by
  simp only [normalDenominatorBase, normalSmoothFactorBase,
    map_mul, map_sub, map_pow, map_ofNat, normalAlgebraAffineEval_aBase,
    normalAlgebraAffineEval_bBase, normalAlgebraAffineEval_dBase]

theorem normalAlgebraAffineEval_denominator_isUnit (p : Parameters T) :
    IsUnit (normalAlgebraAffineEval R p (normalDenominatorBase R)) := by
  rw [normalAlgebraAffineEval_denominator]
  exact (p.d_isUnit.mul p.b_isUnit).mul p.smooth_isUnit

/-- The algebra map from the independent localized presentation determined by a parameter. -/
def normalAlgebraEval (p : Parameters T) : NormalCoordinateRing R →ₐ[R] T where
  __ := IsLocalization.Away.lift (normalDenominatorBase R)
    (normalAlgebraAffineEval_denominator_isUnit R p)
  commutes' r := by
    change IsLocalization.Away.lift (normalDenominatorBase R)
      (normalAlgebraAffineEval_denominator_isUnit R p)
      (algebraMap R (NormalCoordinateRing R) r) = algebraMap R T r
    rw [IsScalarTower.algebraMap_apply R (NormalAffineRing R) (NormalCoordinateRing R),
      IsLocalization.Away.lift_eq]
    exact (normalAlgebraAffineEval R p).commutes r

@[simp] theorem normalAlgebraEval_affine (p : Parameters T) (a : NormalAffineRing R) :
    normalAlgebraEval R p (algebraMap (NormalAffineRing R) (NormalCoordinateRing R) a) =
      normalAlgebraAffineEval R p a :=
  IsLocalization.Away.lift_eq (normalDenominatorBase R)
    (normalAlgebraAffineEval_denominator_isUnit R p) a

@[simp] theorem normalAlgebraEval_aCoord (p : Parameters T) :
    normalAlgebraEval R p (normalACoord R) = p.a := by
  simp [normalACoord]

@[simp] theorem normalAlgebraEval_bCoord (p : Parameters T) :
    normalAlgebraEval R p (normalBCoord R) = p.b := by
  simp [normalBCoord]

@[simp] theorem normalAlgebraEval_dCoord (p : Parameters T) :
    normalAlgebraEval R p (normalDCoord R) = p.d := by
  simp [normalDCoord]

/-- Two maps from the normalized presentation agree if they agree on `A,D`. -/
@[ext] theorem normalAlgebraHom_ext {f g : NormalCoordinateRing R →ₐ[R] T}
    (ha : f (normalACoord R) = g (normalACoord R))
    (hd : f (normalDCoord R) = g (normalDCoord R)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (normalDenominatorBase R))
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact ha
  · exact hd

theorem normalAlgebraEval_unique (p : Parameters T)
    (f : NormalCoordinateRing R →ₐ[R] T)
    (ha : f (normalACoord R) = p.a) (hd : f (normalDCoord R) = p.d) :
    f = normalAlgebraEval R p := by
  apply normalAlgebraHom_ext R
  · simpa only [normalAlgebraEval_aCoord] using! ha
  · simpa only [normalAlgebraEval_dCoord] using! hd

/-- Extract the universal normalized coordinates along an algebra map. -/
def normalAlgebraOfAlgHom (f : NormalCoordinateRing R →ₐ[R] T) : Parameters T :=
  (normalUniversalParameters R).map f.toRingHom

@[simp] theorem normalAlgebraOfAlgHom_a (f : NormalCoordinateRing R →ₐ[R] T) :
    (normalAlgebraOfAlgHom R f).a = f (normalACoord R) := rfl

@[simp] theorem normalAlgebraOfAlgHom_b (f : NormalCoordinateRing R →ₐ[R] T) :
    (normalAlgebraOfAlgHom R f).b = f (normalBCoord R) := rfl

@[simp] theorem normalAlgebraOfAlgHom_d (f : NormalCoordinateRing R →ₐ[R] T) :
    (normalAlgebraOfAlgHom R f).d = f (normalDCoord R) := rfl

theorem normalAlgebraOfAlgHom_eval (p : Parameters T) :
    normalAlgebraOfAlgHom R (normalAlgebraEval R p) = p := by
  apply Parameters.ext <;> simp

theorem normalAlgebraEval_ofAlgHom (f : NormalCoordinateRing R →ₐ[R] T) :
    normalAlgebraEval R (normalAlgebraOfAlgHom R f) = f := by
  apply normalAlgebraHom_ext R <;> simp

/-- The direct normalized presentation represents exactly its nondegenerate parameters. -/
def normalAlgebraParameterEquiv : (NormalCoordinateRing R →ₐ[R] T) ≃ Parameters T where
  toFun := normalAlgebraOfAlgHom R
  invFun := normalAlgebraEval R
  left_inv := normalAlgebraEval_ofAlgHom R
  right_inv := normalAlgebraOfAlgHom_eval R

theorem existsUnique_normalAlgebraEval (p : Parameters T) :
    ∃! f : NormalCoordinateRing R →ₐ[R] T,
      f (normalACoord R) = p.a ∧ f (normalDCoord R) = p.d := by
  refine ⟨normalAlgebraEval R p, ⟨normalAlgebraEval_aCoord R p,
    normalAlgebraEval_dCoord R p⟩, ?_⟩
  intro f hf
  exact normalAlgebraEval_unique R p f hf.1 hf.2

section Naturality

variable {U : Type*} [CommRing U] [Algebra R U]

theorem normalAlgebraEval_map (f : T →ₐ[R] U) (p : Parameters T) :
    normalAlgebraEval R (p.map f.toRingHom) = f.comp (normalAlgebraEval R p) := by
  apply normalAlgebraHom_ext R <;> simp

theorem normalAlgebraOfAlgHom_comp (f : T →ₐ[R] U)
    (g : NormalCoordinateRing R →ₐ[R] T) :
    normalAlgebraOfAlgHom R (f.comp g) =
      (normalAlgebraOfAlgHom R g).map f.toRingHom := by
  apply Parameters.ext <;> rfl

end Naturality
end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.normalAlgebraParameterEquiv
#print axioms VasiuICM.StandardModularIntegralLevelThree.normalAlgebraEval_map
