import Mathlib.Algebra.Polynomial.SpecificDegree
import RequestProject.Vasiu.ModularCurveSpecialPoints
import RequestProject.Vasiu.StandardModularHodgePeriod

/-!
# Discriminants of modular special-point witnesses

A noncentral rational automorphism commuting with a represented modular Hodge
complex structure generates an imaginary quadratic algebra.  This module
proves the first exact arithmetic statement: its rational characteristic
discriminant is strictly negative.
-/

namespace VasiuICM
namespace ModularCurveShimura

open scoped Polynomial

/-- Characteristic discriminant of a rational automorphism witnessing a
modular special point. -/
noncomputable def specialWitnessDiscriminant (q : RationalGL2) : ℚ :=
  let Q := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q
  Matrix.trace (Q : Matrix (Fin 2) (Fin 2) ℚ) ^ 2 -
    4 * Matrix.det (Q : Matrix (Fin 2) (Fin 2) ℚ)

/-- Every noncentral rational automorphism commuting with a modular Hodge
point has negative characteristic discriminant.  Thus its quadratic algebra
is imaginary, which is the arithmetic prerequisite for constructing the CM
centralizer torus at every represented special point. -/
theorem specialWitnessDiscriminant_neg
    (J : HodgeDomain) (q : RationalGL2)
    (hcomm : rationalToRealGL2 q * J.1 = J.1 * rationalToRealGL2 q)
    (hnoncentral :
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q ∉
        Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℚ)) :
    specialWitnessDiscriminant q < 0 := by
  let QR : Matrix (Fin 2) (Fin 2) ℝ := rationalToRealGL2 q
  let QQ : Matrix (Fin 2) (Fin 2) ℚ :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q
  let JM : Matrix (Fin 2) (Fin 2) ℝ := J.1
  have hmap : QR = Matrix.map QQ (algebraMap ℚ ℝ) := by
    change ((rationalToRealGL2 q : RealGL2) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.map
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q :
          Matrix.GeneralLinearGroup (Fin 2) ℚ) :
            Matrix (Fin 2) (Fin 2) ℚ) (algebraMap ℚ ℝ)
    rw [rationalToRealGL2_eq_map]
    rfl
  have hcommM : QR * JM = JM * QR := by
    exact congrArg (fun g : RealGL2 =>
      (g : Matrix (Fin 2) (Fin 2) ℝ)) hcomm
  have h00 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hcommM
  have h10 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hcommM
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  have hsq := StandardModularHodgePeriod.hodgeMatrix_sq J
  have hsq00 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hsq
  have hsq10 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hsq
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
    Matrix.one_apply, if_pos] at hsq00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
    Matrix.one_apply, if_neg (by decide : (1 : Fin 2) ≠ 0)] at hsq10
  have hc : JM 1 0 ≠ 0 :=
    StandardModularHodgePeriod.hodgeMatrix_lowerLeft_ne_zero J
  have hz : QR 1 0 ≠ 0 := by
    intro hz
    rw [hz] at h00 h10
    ring_nf at h00 h10
    have hyprod : QR 0 1 * JM 1 0 = 0 := by nlinarith [h00]
    have hy : QR 0 1 = 0 := (mul_eq_zero.mp hyprod).resolve_right hc
    have hwprod : (QR 1 1 - QR 0 0) * JM 1 0 = 0 := by
      nlinarith [h10]
    have hw : QR 1 1 = QR 0 0 := by
      have := (mul_eq_zero.mp hwprod).resolve_right hc
      linarith
    apply hnoncentral
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨QQ 0 0, ?_⟩
    change Matrix.scalar (Fin 2) (QQ 0 0) = QQ
    have hmap00 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hmap
    have hmap01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hmap
    have hmap10 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hmap
    have hmap11 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hmap
    simp only [Matrix.map_apply] at hmap00 hmap01 hmap10 hmap11
    norm_num at hmap00 hmap01 hmap10 hmap11
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.scalar_apply]
    · have : QQ 0 1 = 0 := by
        have hcast : (QQ 0 1 : ℝ) = 0 := by
          rw [← hmap01]
          exact hy
        exact_mod_cast hcast
      simp [Matrix.scalar_apply, this]
    · have : QQ 1 0 = 0 := by
        have hcast : (QQ 1 0 : ℝ) = 0 := by
          rw [← hmap10]
          exact hz
        exact_mod_cast hcast
      simp [Matrix.scalar_apply, this]
    · have : QQ 1 1 = QQ 0 0 := by
        have hcast : (QQ 1 1 : ℝ) = (QQ 0 0 : ℝ) := by
          rw [← hmap11, ← hmap00]
          exact hw
        exact_mod_cast hcast
      simp [Matrix.scalar_apply, this]
  have htraceJprod : JM 1 0 * (JM 0 0 + JM 1 1) = 0 := by
    nlinarith [hsq10]
  have htraceJ : JM 1 1 = -JM 0 0 := by
    have := (mul_eq_zero.mp htraceJprod).resolve_left hc
    linarith
  have hy : QR 0 1 = JM 0 1 * QR 1 0 / JM 1 0 := by
    apply (eq_div_iff hc).2
    nlinarith [h00]
  have hdiff : QR 1 1 - QR 0 0 =
      (-2 * JM 0 0 * QR 1 0) / JM 1 0 := by
    rw [htraceJ] at h10
    ring_nf at h10
    apply (eq_div_iff hc).2
    nlinarith [h10]
  have hw : QR 1 1 = QR 0 0 -
      2 * JM 0 0 * QR 1 0 / JM 1 0 := by
    calc
      QR 1 1 = QR 0 0 + (QR 1 1 - QR 0 0) := by ring
      _ = QR 0 0 + ((-2 * JM 0 0 * QR 1 0) / JM 1 0) := by rw [hdiff]
      _ = QR 0 0 - 2 * JM 0 0 * QR 1 0 / JM 1 0 := by ring
  have hdiscEq :
      (QR 0 0 + QR 1 1) ^ 2 -
          4 * (QR 0 0 * QR 1 1 - QR 0 1 * QR 1 0) =
        -4 * (QR 1 0 / JM 1 0) ^ 2 := by
    rw [hy, hw]
    field_simp [hc]
    nlinarith [hsq00]
  have hdiscReal :
      Matrix.trace QR ^ 2 - 4 * Matrix.det QR < 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, hdiscEq]
    have hquot : QR 1 0 / JM 1 0 ≠ 0 := div_ne_zero hz hc
    nlinarith [sq_pos_of_ne_zero hquot]
  change Matrix.trace QQ ^ 2 - 4 * Matrix.det QQ < 0
  rw [hmap] at hdiscReal
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.map_apply] at hdiscReal
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  rw [← Rat.cast_lt (K := ℝ)]
  norm_num at hdiscReal ⊢
  nlinarith [hdiscReal]

/-- The monic characteristic quadratic attached to a rational special-point
witness. -/
noncomputable def specialWitnessPolynomial (q : RationalGL2) : ℚ[X] :=
  let Q : Matrix (Fin 2) (Fin 2) ℚ :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q
  Polynomial.C 1 * Polynomial.X ^ 2 +
    Polynomial.C (-Matrix.trace Q) * Polynomial.X +
    Polynomial.C (Matrix.det Q)

/-- The characteristic quadratic of a noncentral special-point witness is
irreducible over `ℚ`. -/
theorem specialWitnessPolynomial_irreducible
    (J : HodgeDomain) (q : RationalGL2)
    (hcomm : rationalToRealGL2 q * J.1 = J.1 * rationalToRealGL2 q)
    (hnoncentral :
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q ∉
        Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℚ)) :
    Irreducible (specialWitnessPolynomial q) := by
  let Q : Matrix (Fin 2) (Fin 2) ℚ :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q
  have hdeg : (specialWitnessPolynomial q).natDegree = 2 := by
    exact Polynomial.natDegree_quadratic (a := (1 : ℚ))
      (b := -Matrix.trace Q) (c := Matrix.det Q) one_ne_zero
  have hmonic : (specialWitnessPolynomial q).Monic := by
    change (specialWitnessPolynomial q).leadingCoeff = 1
    simpa [specialWitnessPolynomial, Q] using!
      (Polynomial.leadingCoeff_quadratic (a := (1 : ℚ))
        (b := -Matrix.trace Q) (c := Matrix.det Q) one_ne_zero)
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r
    rw [Polynomial.mem_roots hmonic.ne_zero]
    intro hrRoot
    have hr := Polynomial.IsRoot.def.mp hrRoot
    have hdisc := specialWitnessDiscriminant_neg J q hcomm hnoncentral
    change Matrix.trace Q ^ 2 - 4 * Matrix.det Q < 0 at hdisc
    simp [specialWitnessPolynomial, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow] at hr
    nlinarith [sq_nonneg (2 * r - Matrix.trace Q)]
  · rw [hdeg]
  · rw [hdeg]
    norm_num

end ModularCurveShimura
end VasiuICM
