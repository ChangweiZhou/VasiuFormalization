import RequestProject.Vasiu.FilteredCubicInfinityRingReadback
import RequestProject.Vasiu.PolynomialCoordinateAwayGeneration

/-! The literal cubic chart has the expected normalized-coordinate universal
property over arbitrary rings. This supplies actual tensor-basechange maps,
not a replacement chart presentation or a flatness assumption. -/
noncomputable section
universe u v
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R]
  (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)

theorem homogeneousCubicChart_eval_surjective :
    Function.Surjective (MvPolynomial.eval₂Hom (homogeneousCubicChartConstants F hF j)
      (homogeneousCubicChartCoordinate F hF j)) := by
  let q := Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)
  let e := MvPolynomial.eval₂Hom (polynomialCoordinateAwayConstants (R := R) j)
    (polynomialCoordinateAwayRatio j)
  have he : q.comp e = MvPolynomial.eval₂Hom (homogeneousCubicChartConstants F hF j)
      (homogeneousCubicChartCoordinate F hF j) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,e,MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply,e,MvPolynomial.eval₂Hom_X']
      rfl
  rw [← he]
  exact Ideal.Quotient.mk_surjective.comp (polynomialCoordinateAway_eval_surjective j)

theorem homogeneousCubicChart_ringHom_ext
    {C : Type v} [CommRing C] (f g : HomogeneousCubicChartRing F hF j →+* C)
    (hc : ∀ r, f (homogeneousCubicChartConstants F hF j r) =
      g (homogeneousCubicChartConstants F hF j r))
    (hx : ∀ i, f (homogeneousCubicChartCoordinate F hF j i) =
      g (homogeneousCubicChartCoordinate F hF j i)) : f = g := by
  let E := MvPolynomial.eval₂Hom (homogeneousCubicChartConstants F hF j)
    (homogeneousCubicChartCoordinate F hF j)
  have h : f.comp E = g.comp E := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply,E,MvPolynomial.eval₂Hom_C] using! hc r
    · intro i
      simpa only [RingHom.comp_apply,E,MvPolynomial.eval₂Hom_X'] using! hx i
  apply RingHom.ext
  intro z
  obtain ⟨a,rfl⟩ := homogeneousCubicChart_eval_surjective F hF j z
  exact DFunLike.congr_fun h a

variable {C : Type v} [CommRing C] (ρ : R →+* C) (a : Fin 3 → C)
  (hj : a j = 1) (hz : MvPolynomial.eval₂Hom ρ a F = 0)

def homogeneousCubicChartEvaluation : HomogeneousCubicChartRing F hF j →+* C :=
  Ideal.Quotient.lift (homogeneousCubicChartIdeal F hF j)
    (homogeneousCoordinateAwayEvaluation ρ a j (by rw [hj]; exact isUnit_one))
    (homogeneousCubicChartIdeal_le_evaluation_ker ρ a j
      (by rw [hj]; exact isUnit_one) F hF hz)

theorem homogeneousCubicChartEvaluation_constant (r : R) :
    homogeneousCubicChartEvaluation F hF j ρ a hj hz
      (homogeneousCubicChartConstants F hF j r) = ρ r := by
  exact homogeneousCoordinateAwayEvaluation_constant ρ a j
    (by rw [hj]; exact isUnit_one) r

theorem homogeneousCubicChartEvaluation_coordinate (i : Fin 3) :
    homogeneousCubicChartEvaluation F hF j ρ a hj hz
      (homogeneousCubicChartCoordinate F hF j i) = a i := by
  change homogeneousCoordinateAwayEvaluation ρ a j (by rw [hj]; exact isUnit_one)
    (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.isHomogeneous_X R j) 1 (MvPolynomial.X i) _) = a i
  simpa only [hj,one_pow,one_mul,MvPolynomial.eval₂Hom_X'] using!
    homogeneousCoordinateAwayEvaluation_mk_spec ρ a j (by rw [hj]; exact isUnit_one)
      1 (MvPolynomial.X i)
      (by simpa only [smul_eq_mul,mul_one] using! MvPolynomial.isHomogeneous_X R i)
end VasiuICM
#print axioms VasiuICM.homogeneousCubicChart_eval_surjective
#print axioms VasiuICM.homogeneousCubicChart_ringHom_ext
#print axioms VasiuICM.homogeneousCubicChartEvaluation_constant
#print axioms VasiuICM.homogeneousCubicChartEvaluation_coordinate
