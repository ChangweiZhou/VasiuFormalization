import RequestProject.Vasiu.ModularCMPoint
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra

/-! # Every special point of the modular datum is a CM point

Roadmap step 3. `exists_modularCMPoint`: a point `J` of `H^±` that is special in the sense of
`IsSpecialHodgePoint` underlies a `ModularCMPoint`, that is, it comes with an imaginary quadratic
field acting on `ℚ²`. So `CanonicalShimuraModel.SatisfiesReciprocity`, which quantifies over
`ModularCMPoint`, imposes the reciprocity law at every special point, and it is not vacuous.
-/

noncomputable section

namespace VasiuICM.ModularCurveShimura

/-- A point of the Hodge domain is a complex structure. -/
theorem hodgeDomain_mul_self (J : HodgeDomain) :
    (J.1 : Matrix (Fin 2) (Fin 2) ℝ) * (J.1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  obtain ⟨J, g, rfl⟩ := J
  have h0 : hImaginaryMatrix * hImaginaryMatrix = (-1 : RealGL2) := Units.ext (by
    rw [Units.val_mul, hImaginaryMatrix_sq, Units.val_neg, Units.val_one])
  have h : g * hImaginaryMatrix * g⁻¹ * (g * hImaginaryMatrix * g⁻¹) = (-1 : RealGL2) := by
    calc g * hImaginaryMatrix * g⁻¹ * (g * hImaginaryMatrix * g⁻¹)
        = g * (hImaginaryMatrix * hImaginaryMatrix) * g⁻¹ := by group
      _ = -1 := by rw [h0]; simp
  have h' := congrArg (fun u : RealGL2 => (u : Matrix (Fin 2) (Fin 2) ℝ)) h
  simpa only [Units.val_mul, Units.val_neg, Units.val_one] using h'

/-- A real matrix commuting with a complex structure `J` is `α + β J`. -/
theorem exists_eq_add_smul_of_commute {J A : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J * J = -1)
    (h : A * J = J * A) : ∃ β : ℝ, A =
      ((A 0 0 + A 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • J := by
  have e (i j) := congrFun (congrFun hJ i) j
  have f (i j) := congrFun (congrFun h i) j
  have e00 := e 0 0
  have e10 := e 1 0
  have f00 := f 0 0
  have f10 := f 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply] at e00 e10 f00 f10
  norm_num at e00 e10
  have hr : J 1 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at e00
    nlinarith [mul_self_nonneg (J 0 0)]
  have htr : J 1 1 = -J 0 0 := by
    apply mul_left_cancel₀ hr
    linear_combination e10
  rw [htr] at f10
  refine ⟨A 1 0 / J 1 0, ?_⟩
  have g00 : A 0 0 = (A 0 0 + A 1 1) / 2 + A 1 0 / J 1 0 * J 0 0 := by
    field_simp
    linear_combination -f10
  have g01 : A 0 1 = A 1 0 / J 1 0 * J 0 1 := by
    field_simp
    linear_combination f00
  have g10 : A 1 0 = A 1 0 / J 1 0 * J 1 0 := by field_simp
  have g11 : A 1 1 = (A 0 0 + A 1 1) / 2 + A 1 0 / J 1 0 * J 1 1 := by
    rw [htr]
    field_simp
    linear_combination f10
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using g00
  · simpa using g01
  · simpa using g10
  · simpa using g11

/-- **Every special point is a CM point.** -/
theorem exists_modularCMPoint (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    ∃ P : ModularCMPoint, P.J = J := by
  obtain ⟨q, hcomm, hq⟩ := hJ
  rw [rationalToRealGL2_eq_map] at hcomm
  generalize GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q = A at hcomm hq
  let B : Matrix (Fin 2) (Fin 2) ℚ := A.1
  let JR : Matrix (Fin 2) (Fin 2) ℝ := J.1.1
  have hJJ : JR * JR = -1 := hodgeDomain_mul_self J
  have hc : B.map (algebraMap ℚ ℝ) * JR = JR * B.map (algebraMap ℚ ℝ) :=
    congrArg (fun u : RealGL2 => (u : Matrix (Fin 2) (Fin 2) ℝ)) hcomm
  obtain ⟨β, hβ⟩ := exists_eq_add_smul_of_commute hJJ hc
  -- the traceless part `C = 2B - tr B` is `2β J`
  let t : ℚ := B 0 0 + B 1 1
  let C : Matrix (Fin 2) (Fin 2) ℚ := (2 : ℚ) • B - t • 1
  have hC : C.map (algebraMap ℚ ℝ) = (2 * β) • JR := by
    have h1 : C.map (algebraMap ℚ ℝ) = (2 : ℝ) • B.map (algebraMap ℚ ℝ) - (t : ℝ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C]
    have h2 : (t : ℝ) = B.map (algebraMap ℚ ℝ) 0 0 + B.map (algebraMap ℚ ℝ) 1 1 := by simp [t]
    have h3 : (2 : ℝ) • B.map (algebraMap ℚ ℝ) = (t : ℝ) • 1 + (2 * β) • JR := by
      conv_lhs => rw [hβ]
      rw [h2, smul_add, smul_smul, smul_smul]
      congr 2
      ring
    rw [h1, h3, add_sub_cancel_left]
  -- its square is a negative rational number
  let m : ℚ := C 0 0 ^ 2 + C 0 1 * C 1 0
  have htr : C 1 1 = -C 0 0 := by simp [C, t]; ring
  have hCC : C * C = m • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, htr, m] <;> ring
  have hm : (m : ℝ) = -(4 * β ^ 2) := by
    have h1 : (C * C).map (algebraMap ℚ ℝ) = -(4 * β ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.map_mul, hC, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_neg, neg_smul]
      congr 2
      ring
    rw [hCC] at h1
    simpa using congrFun (congrFun h1 0) 0
  have hβ0 : β ≠ 0 := by
    intro h0
    apply hq
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    have hC0 : C = 0 := by
      apply Matrix.map_injective (algebraMap ℚ ℝ).injective
      change C.map (algebraMap ℚ ℝ) = (0 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)
      rw [hC, h0]
      ext i j
      simp
    refine ⟨t / 2, ?_⟩
    have h2 : (2 : ℚ) • B = t • 1 := sub_eq_zero.mp hC0
    have h3 : B = (t / 2) • 1 := by
      calc B = (1 / 2 : ℚ) • ((2 : ℚ) • B) := by rw [smul_smul]; norm_num
        _ = (t / 2) • 1 := by rw [h2, smul_smul]; congr 1; ring
    change Matrix.scalar (Fin 2) (t / 2) = B
    rw [h3, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  have hm0 : m < 0 := by
    have : (m : ℝ) < 0 := by
      rw [hm]
      have := sq_pos_of_ne_zero hβ0
      linarith
    exact_mod_cast this
  have : Fact (∀ r : ℚ, r ^ 2 ≠ m + 0 * r) := ⟨fun r hr => by nlinarith [sq_nonneg r]⟩
  let E := QuadraticAlgebra ℚ m 0
  have : Module.Finite ℚ E := Module.finite_of_finrank_pos (by
    rw [QuadraticAlgebra.finrank_eq_two]; norm_num)
  have : CharZero E := algebraRat.charZero E
  have : NumberField E := {}
  let act : E →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    QuadraticAlgebra.lift ⟨C, by rw [hCC, zero_smul, add_zero]⟩
  let emb : E →ₐ[ℚ] ℂ := QuadraticAlgebra.lift ⟨((2 * β : ℝ) : ℂ) * Complex.I, by
    have h1 : ((2 * β : ℝ) : ℂ) * Complex.I * (((2 * β : ℝ) : ℂ) * Complex.I) =
        ((-(4 * β ^ 2) : ℝ) : ℂ) := by
      push_cast
      linear_combination (4 * (β : ℂ) ^ 2) * Complex.I_mul_I
    rw [h1, ← hm, zero_smul, add_zero, Rat.smul_def]
    push_cast
    ring⟩
  refine ⟨{ E := E, finrank_eq := QuadraticAlgebra.finrank_eq_two _ _, embedding := emb.toRingHom,
            action := act, J := J, compatible := fun e => ?_ }, rfl⟩
  have h1 : act e = e.re • 1 + e.im • C := rfl
  have h2 : emb.toRingHom e = e.re • (1 : ℂ) + e.im • (((2 * β : ℝ) : ℂ) * Complex.I) := rfl
  have hre : (emb.toRingHom e).re = e.re := by
    rw [h2]
    simp [Rat.smul_def]
  have him : (emb.toRingHom e).im = e.im * (2 * β) := by
    rw [h2]
    simp [Rat.smul_def]
  have h3 : (act e).map (algebraMap ℚ ℝ) =
      (e.re : ℝ) • 1 + (e.im : ℝ) • C.map (algebraMap ℚ ℝ) := by
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h3, hC, hre, him, smul_smul]

end VasiuICM.ModularCurveShimura
#print axioms VasiuICM.ModularCurveShimura.exists_modularCMPoint
