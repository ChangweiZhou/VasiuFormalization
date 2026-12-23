import RequestProject.Vasiu.HomogeneousCoordinateAwayPolynomialEval
import Mathlib.Algebra.Polynomial.Bivariate

/-! The actual degree-zero two-coordinate chart is the bivariate polynomial
ring, with explicit mutually inverse maps retaining constants and both ratios. -/
noncomputable section
universe u
open HomogeneousLocalization Polynomial
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R]

abbrev HomogeneousChartTwoAway (R : Type u) [CommRing R] :=
  Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X (2 : Fin 3))

def chartTwoPolynomialToAway : R[X][X] →+* HomogeneousChartTwoAway R :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (homogeneousCoordinateAwayConstants (R := R) 2)
      (homogeneousCoordinateAwayRatio 2 0)) (homogeneousCoordinateAwayRatio 2 1)

def chartTwoAwayToPolynomial : HomogeneousChartTwoAway R →+* R[X][X] :=
  homogeneousCoordinateAwayEvaluation (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X,Polynomial.X,1] 2 isUnit_one

theorem chartTwoAwayToPolynomial_mk
    (n : ℕ) (p : MvPolynomial (Fin 3) R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) R (n • (1 : ℕ))) :
    chartTwoAwayToPolynomial (R := R) (Away.mk _ (MvPolynomial.isHomogeneous_X R 2) n p hp) =
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X,Polynomial.X,1] p := by
  simpa only [chartTwoAwayToPolynomial,Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one,one_pow,one_mul] using!
    homogeneousCoordinateAwayEvaluation_mk_spec
      (Polynomial.C.comp Polynomial.C : R →+* R[X][X])
      (![Polynomial.C Polynomial.X,Polynomial.X,1] : Fin 3 → R[X][X]) 2
      (by change IsUnit (1 : R[X][X]); exact isUnit_one) n p hp

@[simp] theorem chartTwoAwayToPolynomial_constant (r : R) :
    chartTwoAwayToPolynomial (R := R) (homogeneousCoordinateAwayConstants (R := R) 2 r) =
      Polynomial.C (Polynomial.C r) := by
  have hC : homogeneousCoordinateAwayConstants (R := R) 2 r =
      Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
        (MvPolynomial.isHomogeneous_X R 2) 0 (MvPolynomial.C r)
        (by simpa using! MvPolynomial.isHomogeneous_C (σ := Fin 3) r) := by
    apply HomogeneousLocalization.val_injective _
    change Localization.mk (MvPolynomial.C r) (1 : Submonoid.powers (MvPolynomial.X (2 : Fin 3))) =
      Localization.mk (MvPolynomial.C r) ⟨MvPolynomial.X (2 : Fin 3)^0,_⟩
    congr 1
  rw [hC,chartTwoAwayToPolynomial_mk]
  simp only [MvPolynomial.eval₂Hom_C,RingHom.comp_apply]

@[simp] theorem chartTwoAwayToPolynomial_ratio (i : Fin 3) :
    chartTwoAwayToPolynomial (R := R) (homogeneousCoordinateAwayRatio (R := R) 2 i) =
      ![Polynomial.C Polynomial.X,Polynomial.X,1] i := by
  rw [homogeneousCoordinateAwayRatio,chartTwoAwayToPolynomial_mk]
  exact MvPolynomial.eval₂Hom_X' _ _ _

@[simp] theorem chartTwoPolynomialToAway_CC (r : R) :
    chartTwoPolynomialToAway (R := R) (Polynomial.C (Polynomial.C r)) =
      homogeneousCoordinateAwayConstants (R := R) 2 r := by
  simp only [chartTwoPolynomialToAway,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]

@[simp] theorem chartTwoPolynomialToAway_CX :
    chartTwoPolynomialToAway (R := R) (Polynomial.C Polynomial.X : R[X][X]) =
      homogeneousCoordinateAwayRatio (R := R) 2 0 := by
  simp only [chartTwoPolynomialToAway,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]

@[simp] theorem chartTwoPolynomialToAway_X :
    chartTwoPolynomialToAway (R := R) (Polynomial.X : R[X][X]) =
      homogeneousCoordinateAwayRatio (R := R) 2 1 := by
  simp only [chartTwoPolynomialToAway,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]

theorem chartTwoAwayToPolynomial_leftInverse :
    Function.LeftInverse (chartTwoAwayToPolynomial (R := R)) (chartTwoPolynomialToAway (R := R)) := by
  have h : (chartTwoAwayToPolynomial (R := R)).comp (chartTwoPolynomialToAway (R := R)) = RingHom.id (R[X][X]) := by
    ext r <;> simp
  intro p
  exact DFunLike.congr_fun h p

theorem chartTwoAwayToPolynomial_rightInverse :
    Function.RightInverse (chartTwoAwayToPolynomial (R := R)) (chartTwoPolynomialToAway (R := R)) := by
  intro z
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective
    (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.isHomogeneous_X R 2) z
  rw [chartTwoAwayToPolynomial_mk,MvPolynomial.map_eval₂Hom]
  have hc : (chartTwoPolynomialToAway (R := R)).comp (Polynomial.C.comp Polynomial.C) =
      homogeneousCoordinateAwayConstants (R := R) 2 := by
    apply RingHom.ext
    intro r
    exact chartTwoPolynomialToAway_CC r
  have ha : (fun i : Fin 3 => chartTwoPolynomialToAway (R := R)
      (![Polynomial.C Polynomial.X,Polynomial.X,1] i)) =
      homogeneousCoordinateAwayRatio 2 := by
    funext i
    fin_cases i <;> simp [homogeneousCoordinateAwayRatio_self]
  rw [hc,ha]
  exact homogeneousCoordinateAway_homogeneous_eval p n
    (by simpa only [smul_eq_mul,mul_one] using! hp) 2

def homogeneousChartTwoPolynomialEquiv : HomogeneousChartTwoAway R ≃+* R[X][X] :=
  { chartTwoAwayToPolynomial (R := R) with
    invFun := chartTwoPolynomialToAway (R := R)
    left_inv := chartTwoAwayToPolynomial_rightInverse
    right_inv := chartTwoAwayToPolynomial_leftInverse }

end VasiuICM
#print axioms VasiuICM.homogeneousChartTwoPolynomialEquiv
