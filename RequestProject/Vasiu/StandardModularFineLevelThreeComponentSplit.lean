import Mathlib.Algebra.Algebra.Hom.Rat
import RequestProject.Vasiu.StandardModularFineLevelThreeGroupScheme
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Nontrivial cyclotomic splitting of the fixed level-three base

This is a prerequisite for selecting actual geometric components in the
Va3 6.2.3 source field C. The existing coordinate-ring cube root satisfies
X^2 + X + 1. Over C its two distinct roots give comaximal principal ideals
whose product is zero, hence an exact product decomposition of the actual
scalar-extended coordinate ring. The fixed complex evaluation and its
conjugate give a point on each factor, so neither factor is the zero ring.

Connectedness of each factor, descent to the component field, and comparison
with the production generic schemes are NOT asserted here. In particular,
this does not construct Va3GenericComponentComparison or select its Galois base.
-/

noncomputable section
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace VasiuICM.StandardModularLevelThreeComponentSplit
open StandardModularFineLevelThreeScheme
open scoped TensorProduct
abbrev R := ℂ ⊗[ℚ] CoordinateRing
def root : ℂ := coordinateEval zeta
def universalRoot : R := Algebra.TensorProduct.includeRight zeta
theorem root_relation : root^2+root+1=0 := by
  have h := congrArg coordinateEval zeta_cyclotomic
  simpa only [map_pow,map_add,map_one,map_zero] using! h
theorem universalRoot_relation : universalRoot^2+universalRoot+1=0 := by
  have h := congrArg (Algebra.TensorProduct.includeRight : CoordinateRing →ₐ[ℚ] R)
    zeta_cyclotomic
  simpa only [map_pow,map_add,map_one,map_zero] using! h
theorem roots_distinct : 2*root+1 ≠ 0 := by
  intro h
  have hr := root_relation
  have : (3 : ℂ) = 0 := by linear_combination 4*hr-(2*root+1)*h
  norm_num at this
def firstFactor : R := universalRoot-algebraMap ℂ R root
def secondFactor : R := universalRoot+algebraMap ℂ R root+1
def firstIdeal : Ideal R := Ideal.span {firstFactor}
def secondIdeal : Ideal R := Ideal.span {secondFactor}
theorem factors_product : firstFactor*secondFactor=0 := by
  have hr := congrArg (algebraMap ℂ R) root_relation
  simp only [map_add, map_pow, map_one, map_zero] at hr
  calc
    _ = (universalRoot^2+universalRoot+1) -
        ((algebraMap ℂ R root)^2+algebraMap ℂ R root+1) := by
      unfold firstFactor secondFactor
      ring
    _ = 0 := by rw [universalRoot_relation,hr,sub_self]
theorem factors_coprime : IsCoprime firstFactor secondFactor := by
  let d : Rˣ := Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 _ roots_distinct)
  have hd : (d : R) = 2*algebraMap ℂ R root+1 := by
    change (algebraMap ℂ R) (2*root+1) = _
    rw [map_add,map_mul,map_ofNat,map_one]
  refine ⟨-(↑(d⁻¹) : R), ↑(d⁻¹), ?_⟩
  calc
    _ = (↑(d⁻¹) : R) * (2*algebraMap ℂ R root+1) := by
      dsimp [firstFactor,secondFactor]; ring
    _ = 1 := by rw [← hd]; exact Units.inv_mul d
theorem ideals_coprime : IsCoprime firstIdeal secondIdeal :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr factors_coprime
theorem ideals_product : firstIdeal*secondIdeal=⊥ := by
  rw [firstIdeal,secondIdeal,Ideal.span_singleton_mul_span_singleton,factors_product,
    Ideal.span_singleton_zero]
def coordinateRingSplit : R ≃+* (R ⧸ firstIdeal) × (R ⧸ secondIdeal) :=
  (RingEquiv.quotientBot R).symm |>.trans
    ((Ideal.quotEquivOfEq ideals_product.symm).trans
      (Ideal.quotientMulEquivQuotientProd firstIdeal secondIdeal ideals_coprime))
theorem root_conjugate : star root + root + 1 = 0 := by
  have hre := congrArg Complex.re root_relation
  have him := congrArg Complex.im root_relation
  simp only [pow_two,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im] at hre him
  have hi : root.im ≠ 0 := by
    intro h
    rw [h] at hre
    nlinarith [sq_nonneg (root.re+1/2)]
  have hmul : root.im*(2*root.re+1)=0 := by nlinarith [him]
  have hh := (mul_eq_zero.mp hmul).resolve_left hi
  apply Complex.ext
  · change root.re+root.re+1=0
    linarith
  · change -root.im+root.im+0=0
    ring

def positiveEval : R →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) coordinateEval.toRatAlgHom
    (fun _ _ => Commute.all _ _)
def negativeEval : R →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ)
    ((starRingEnd ℂ).comp coordinateEval).toRatAlgHom (fun _ _ => Commute.all _ _)
theorem positiveEval_root : positiveEval universalRoot=root := by
  change 1*coordinateEval zeta=root
  exact one_mul _
theorem negativeEval_root : negativeEval universalRoot=star root := by
  change 1*star (coordinateEval zeta)=star root
  exact one_mul _
theorem positiveEval_first : positiveEval firstFactor=0 := by
  rw [firstFactor,map_sub,positiveEval_root,positiveEval.commutes]
  exact sub_self _
theorem negativeEval_second : negativeEval secondFactor=0 := by
  rw [secondFactor,map_add,map_add,negativeEval_root,negativeEval.commutes,map_one]
  exact root_conjugate

def firstPoint : (R ⧸ firstIdeal) →+* ℂ :=
  Ideal.Quotient.lift firstIdeal positiveEval.toRingHom
    (show firstIdeal ≤ RingHom.ker positiveEval.toRingHom from Ideal.span_le.mpr (by
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact positiveEval_first))
def secondPoint : (R ⧸ secondIdeal) →+* ℂ :=
  Ideal.Quotient.lift secondIdeal negativeEval.toRingHom
    (show secondIdeal ≤ RingHom.ker negativeEval.toRingHom from Ideal.span_le.mpr (by
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact negativeEval_second))
instance : Nontrivial (R ⧸ firstIdeal) := firstPoint.domain_nontrivial
instance : Nontrivial (R ⧸ secondIdeal) := secondPoint.domain_nontrivial
end VasiuICM.StandardModularLevelThreeComponentSplit

