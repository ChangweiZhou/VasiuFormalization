import RequestProject.Vasiu.HomogeneousCoordinateAwayPolynomialEval
import Mathlib.Algebra.Polynomial.Bivariate

/-! The actual degree-zero zero-coordinate chart is the bivariate polynomial
ring, with explicit mutually inverse maps retaining constants and both ratios. -/
noncomputable section
universe u
open HomogeneousLocalization Polynomial
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R]

abbrev HomogeneousChartZeroAway (R : Type u) [CommRing R] :=
  Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X (0 : Fin 3))

def chartZeroPolynomialToAway : R[X][X] →+* HomogeneousChartZeroAway R :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (homogeneousCoordinateAwayConstants (R := R) 0)
      (homogeneousCoordinateAwayRatio 0 1)) (homogeneousCoordinateAwayRatio 0 2)

def chartZeroAwayToPolynomial : HomogeneousChartZeroAway R →+* R[X][X] :=
  homogeneousCoordinateAwayEvaluation (Polynomial.C.comp Polynomial.C)
    ![1,Polynomial.C Polynomial.X,Polynomial.X] 0 isUnit_one

theorem chartZeroAwayToPolynomial_mk
    (n : ℕ) (p : MvPolynomial (Fin 3) R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) R (n • (1 : ℕ))) :
    chartZeroAwayToPolynomial (R := R) (Away.mk _ (MvPolynomial.isHomogeneous_X R 0) n p hp) =
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![1,Polynomial.C Polynomial.X,Polynomial.X] p := by
  simpa only [chartZeroAwayToPolynomial,Matrix.cons_val_zero,one_pow,one_mul] using!
    homogeneousCoordinateAwayEvaluation_mk_spec
      (Polynomial.C.comp Polynomial.C : R →+* R[X][X])
      (![1,Polynomial.C Polynomial.X,Polynomial.X] : Fin 3 → R[X][X]) 0
      (by change IsUnit (1 : R[X][X]); exact isUnit_one) n p hp

@[simp] theorem chartZeroAwayToPolynomial_constant (r : R) :
    chartZeroAwayToPolynomial (R := R) (homogeneousCoordinateAwayConstants (R := R) 0 r) =
      Polynomial.C (Polynomial.C r) := by
  have hC : homogeneousCoordinateAwayConstants (R := R) 0 r =
      Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
        (MvPolynomial.isHomogeneous_X R 0) 0 (MvPolynomial.C r)
        (by simpa using! MvPolynomial.isHomogeneous_C (σ := Fin 3) r) := by
    apply HomogeneousLocalization.val_injective _
    change Localization.mk (MvPolynomial.C r) (1 : Submonoid.powers (MvPolynomial.X (0 : Fin 3))) =
      Localization.mk (MvPolynomial.C r) ⟨MvPolynomial.X (0 : Fin 3)^0,_⟩
    congr 1
  rw [hC,chartZeroAwayToPolynomial_mk]
  simp only [MvPolynomial.eval₂Hom_C,RingHom.comp_apply]

@[simp] theorem chartZeroAwayToPolynomial_ratio (i : Fin 3) :
    chartZeroAwayToPolynomial (R := R) (homogeneousCoordinateAwayRatio (R := R) 0 i) =
      ![1,Polynomial.C Polynomial.X,Polynomial.X] i := by
  rw [homogeneousCoordinateAwayRatio,chartZeroAwayToPolynomial_mk]
  exact MvPolynomial.eval₂Hom_X' _ _ _

@[simp] theorem chartZeroPolynomialToAway_CC (r : R) :
    chartZeroPolynomialToAway (R := R) (Polynomial.C (Polynomial.C r)) =
      homogeneousCoordinateAwayConstants (R := R) 0 r := by
  simp only [chartZeroPolynomialToAway,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]

@[simp] theorem chartZeroPolynomialToAway_CX :
    chartZeroPolynomialToAway (R := R) (Polynomial.C Polynomial.X : R[X][X]) =
      homogeneousCoordinateAwayRatio (R := R) 0 1 := by
  simp only [chartZeroPolynomialToAway,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]

@[simp] theorem chartZeroPolynomialToAway_X :
    chartZeroPolynomialToAway (R := R) (Polynomial.X : R[X][X]) =
      homogeneousCoordinateAwayRatio (R := R) 0 2 := by
  simp only [chartZeroPolynomialToAway,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]

theorem chartZeroAwayToPolynomial_leftInverse :
    Function.LeftInverse (chartZeroAwayToPolynomial (R := R)) (chartZeroPolynomialToAway (R := R)) := by
  have h : (chartZeroAwayToPolynomial (R := R)).comp (chartZeroPolynomialToAway (R := R)) = RingHom.id (R[X][X]) := by
    ext r <;> simp
  intro p
  exact DFunLike.congr_fun h p

theorem chartZeroAwayToPolynomial_rightInverse :
    Function.RightInverse (chartZeroAwayToPolynomial (R := R)) (chartZeroPolynomialToAway (R := R)) := by
  intro z
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective
    (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.isHomogeneous_X R 0) z
  rw [chartZeroAwayToPolynomial_mk,MvPolynomial.map_eval₂Hom]
  have hc : (chartZeroPolynomialToAway (R := R)).comp (Polynomial.C.comp Polynomial.C) =
      homogeneousCoordinateAwayConstants (R := R) 0 := by
    apply RingHom.ext
    intro r
    exact chartZeroPolynomialToAway_CC r
  have ha : (fun i : Fin 3 => chartZeroPolynomialToAway (R := R)
      (![1,Polynomial.C Polynomial.X,Polynomial.X] i)) =
      homogeneousCoordinateAwayRatio 0 := by
    funext i
    fin_cases i <;> simp [homogeneousCoordinateAwayRatio_self]
  rw [hc,ha]
  exact homogeneousCoordinateAway_homogeneous_eval p n
    (by simpa only [smul_eq_mul,mul_one] using! hp) 0

def homogeneousChartZeroPolynomialEquiv : HomogeneousChartZeroAway R ≃+* R[X][X] :=
  { chartZeroAwayToPolynomial (R := R) with
    invFun := chartZeroPolynomialToAway (R := R)
    left_inv := chartZeroAwayToPolynomial_rightInverse
    right_inv := chartZeroAwayToPolynomial_leftInverse }

end VasiuICM
#print axioms VasiuICM.homogeneousChartZeroPolynomialEquiv
