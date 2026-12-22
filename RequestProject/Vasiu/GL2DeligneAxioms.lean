import Mathlib.Data.Real.Basic
import RequestProject.Concrete.PerfectAlternating
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace VasiuICM

namespace GL2DeligneAxioms

open scoped Matrix

/-- Multiplication by `i` on the standard real plane. -/
def J : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

theorem J_sq : J * J = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]

/-- The infinitesimal adjoint action of the compact generator. -/
def hodgeCommutator (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  J * X - X * J

theorem hodgeCommutator_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    hodgeCommutator X =
      !![-X 1 0 - X 0 1, X 0 0 - X 1 1;
         X 0 0 - X 1 1, X 0 1 + X 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeCommutator, J, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- SV1 in its real infinitesimal form: the only complex weights of the
adjoint action are `0`, `2i`, and `-2i`. -/
theorem hodgeCommutator_cubic (X : Matrix (Fin 2) (Fin 2) ℝ) :
    hodgeCommutator (hodgeCommutator (hodgeCommutator X)) =
      -4 • hodgeCommutator X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeCommutator_eq] <;>
    ring

/-- Conjugation by `h(i)` on the matrix Lie algebra.  Since `J⁻¹ = -J`, this
is the concrete adjoint involution. -/
def cartanAction (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  J * X * (-J)

theorem cartanAction_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    cartanAction X =
      !![X 1 1, -X 1 0; -X 0 1, X 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanAction, J, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

theorem cartanAction_involutive (X : Matrix (Fin 2) (Fin 2) ℝ) :
    cartanAction (cartanAction X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanAction_eq]

/-- The Killing form on `sl₂(R)`, written on traceless matrices. -/
def killingForm (X Y : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  4 * Matrix.trace (X * Y)

/-- The rank-two form of SV1, stated as the minimal-polynomial condition for
the infinitesimal adjoint circle action. -/
def DeligneHodgeCondition (K : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  let D := fun X : Matrix (Fin 2) (Fin 2) ℝ => K * X - X * K
  ∀ X, D (D (D X)) = -4 • D X

/-- The rank-two form of SV2.  The first clause identifies `-K` with the
inverse of `K`; the second is Cartan positivity on the adjoint Lie algebra
`sl₂(R)`. -/
def IsCartanInvolution (K : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  K * K = -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.trace X = 0 → X ≠ 0 →
        0 < -killingForm X (K * X * (-K))

theorem J_deligneHodgeCondition : DeligneHodgeCondition J := by
  intro X
  exact hodgeCommutator_cubic X

/-- The Cartan form `-B(X, theta X)` is positive on the nonzero traceless
matrices.  This is the concrete SV2 calculation for `PGL₂(R)`. -/
theorem cartan_positive_on_traceZero
    (X : Matrix (Fin 2) (Fin 2) ℝ)
    (htrace : Matrix.trace X = 0) (hX : X ≠ 0) :
    0 < -killingForm X (cartanAction X) := by
  have htrace' : X 1 1 = -X 0 0 := by
    rw [Matrix.trace_fin_two] at htrace
    linarith
  have hcoords : X 0 0 ≠ 0 ∨ X 0 1 ≠ 0 ∨ X 1 0 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hX
    ext i j
    fin_cases i <;> fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
    · simpa [htrace', h.1]
  rw [cartanAction_eq]
  simp [killingForm, Matrix.trace_fin_two, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, htrace']
  rcases hcoords with h00 | h01 | h10
  · nlinarith [sq_pos_of_ne_zero h00, sq_nonneg (X 0 1), sq_nonneg (X 1 0)]
  · nlinarith [sq_nonneg (X 0 0), sq_pos_of_ne_zero h01, sq_nonneg (X 1 0)]
  · nlinarith [sq_nonneg (X 0 0), sq_nonneg (X 0 1), sq_pos_of_ne_zero h10]

theorem J_isCartanInvolution : IsCartanInvolution J := by
  refine ⟨J_sq, ?_⟩
  intro X htrace hX
  exact cartan_positive_on_traceZero X htrace hX

/-- A scalar complex structure cannot induce a Cartan involution on the
adjoint `sl₂`: its Cartan form is negative on the split diagonal direction. -/
theorem scalarComplexStructure_not_isCartanInvolution :
    ¬ IsCartanInvolution (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have hsq := h.1
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 0) hsq
  norm_num at h00

/-! ## The unique rational adjoint factor and SV3 -/

abbrev sl2Q := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

def H : sl2Q :=
  LieAlgebra.SpecialLinear.singleSubSingle (R := ℚ) 0 1 1

def E : sl2Q :=
  LieAlgebra.SpecialLinear.single (R := ℚ) 0 1 (by decide) 1

def F : sl2Q :=
  LieAlgebra.SpecialLinear.single (R := ℚ) 1 0 (by decide) 1

theorem H_ne_zero : H ≠ 0 := by
  intro h
  have h00 := congrArg (fun X : sl2Q => X.1 0 0) h
  norm_num [H] at h00

theorem lie_E_F : ⁅E, F⁆ = H := by
  apply Subtype.ext
  change E.1 * F.1 - F.1 * E.1 = H.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, E, F, LieAlgebra.SpecialLinear.sl_bracket,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem lie_H_E : ⁅H, E⁆ = 2 • E := by
  apply Subtype.ext
  change H.1 * E.1 - E.1 * H.1 = (2 • E).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, E, LieAlgebra.SpecialLinear.sl_bracket,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem lie_H_F : ⁅H, F⁆ = -(2 • F) := by
  apply Subtype.ext
  change H.1 * F.1 - F.1 * H.1 = (-(2 • F)).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, F, LieAlgebra.SpecialLinear.sl_bracket,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem lie_F_E : ⁅F, E⁆ = -H := by
  rw [← lie_skew F E, lie_E_F]

theorem lie_F_H : ⁅F, H⁆ = 2 • F := by
  rw [← lie_skew F H, lie_H_F, neg_neg]

theorem lie_E_H : ⁅E, H⁆ = -(2 • E) := by
  rw [← lie_skew E H, lie_H_E]

theorem sl2_decompose (X : sl2Q) :
    X = X.1 0 0 • H + X.1 0 1 • E + X.1 1 0 • F := by
  have htrace : X.1 0 0 + X.1 1 1 = 0 := by
    have htrace0 : Matrix.trace X.1 = 0 := X.2
    simpa [Matrix.trace_fin_two] using! htrace0
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, E, F] <;> linarith

theorem lie_H (X : sl2Q) :
    ⁅H, X⁆ = (2 * X.1 0 1) • E - (2 * X.1 1 0) • F := by
  calc
    ⁅H, X⁆ = ⁅H, X.1 0 0 • H + X.1 0 1 • E + X.1 1 0 • F⁆ := by
      rw [← sl2_decompose X]
    _ = _ := by
      simp only [lie_add, lie_smul, lie_H_E, lie_H_F, lie_self,
        smul_zero, zero_add, smul_smul]
      module

theorem isolate_E (X : sl2Q) :
    ⁅H, ⁅H, X⁆⁆ + 2 • ⁅H, X⁆ = (8 * X.1 0 1) • E := by
  rw [lie_H X]
  simp only [lie_sub, lie_smul, lie_H_E, lie_H_F, smul_sub,
    smul_smul]
  module

theorem isolate_F (X : sl2Q) :
    ⁅H, ⁅H, X⁆⁆ - 2 • ⁅H, X⁆ = (8 * X.1 1 0) • F := by
  rw [lie_H X]
  simp only [lie_sub, lie_smul, lie_H_E, lie_H_F, smul_sub,
    smul_smul]
  module

theorem E_mem_of_nonzero_multiple (I : LieIdeal ℚ sl2Q)
    {c : ℚ} (hc : c ≠ 0) (hmem : c • E ∈ I) : E ∈ I := by
  have h := I.smul_mem (c⁻¹) hmem
  simpa [smul_smul, hc] using! h

theorem F_mem_of_nonzero_multiple (I : LieIdeal ℚ sl2Q)
    {c : ℚ} (hc : c ≠ 0) (hmem : c • F ∈ I) : F ∈ I := by
  have h := I.smul_mem (c⁻¹) hmem
  simpa [smul_smul, hc] using! h

theorem all_basis_mem_of_E_mem (I : LieIdeal ℚ sl2Q) (hE : E ∈ I) :
    H ∈ I ∧ F ∈ I := by
  have hFE : ⁅F, E⁆ ∈ I := I.lie_mem hE
  have hH : H ∈ I := by
    rw [lie_F_E] at hFE
    simpa using! I.neg_mem hFE
  have hFH : ⁅F, H⁆ ∈ I := I.lie_mem hH
  have h2F : (2 : ℚ) • F ∈ I := by
    simpa [lie_F_H] using! hFH
  exact ⟨hH, F_mem_of_nonzero_multiple I (by norm_num) h2F⟩

theorem all_basis_mem_of_F_mem (I : LieIdeal ℚ sl2Q) (hF : F ∈ I) :
    H ∈ I ∧ E ∈ I := by
  have hEF : ⁅E, F⁆ ∈ I := I.lie_mem hF
  have hH : H ∈ I := by simpa [lie_E_F] using! hEF
  have hEH : ⁅E, H⁆ ∈ I := I.lie_mem hH
  have h2E : (2 : ℚ) • E ∈ I := by
    rw [lie_E_H] at hEH
    simpa using! I.neg_mem hEH
  exact ⟨hH, E_mem_of_nonzero_multiple I (by norm_num) h2E⟩

theorem all_basis_mem_of_H_mem (I : LieIdeal ℚ sl2Q) (hH : H ∈ I) :
    E ∈ I ∧ F ∈ I := by
  have hEH : ⁅E, H⁆ ∈ I := I.lie_mem hH
  have hm2E : -(2 : ℚ) • E ∈ I := by simpa [lie_E_H] using! hEH
  have hE : E ∈ I := E_mem_of_nonzero_multiple I (by norm_num) hm2E
  exact ⟨hE, (all_basis_mem_of_E_mem I hE).2⟩

theorem sl2Q_ideal_eq_bot_or_top (I : LieIdeal ℚ sl2Q) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  have hex : ∃ X : sl2Q, X ∈ I ∧ X ≠ 0 := by
    by_contra h
    push_neg at h
    apply hbot
    ext X
    simp only [LieSubmodule.mem_bot]
    exact ⟨fun hX => h X hX, fun hX => hX ▸ I.zero_mem⟩
  obtain ⟨X, hXI, hX0⟩ := hex
  have had1 : ⁅H, X⁆ ∈ I := I.lie_mem hXI
  have had2 : ⁅H, ⁅H, X⁆⁆ ∈ I := I.lie_mem had1
  have hHEF : H ∈ I ∧ E ∈ I ∧ F ∈ I := by
    by_cases h01 : X.1 0 1 = 0
    · by_cases h10 : X.1 1 0 = 0
      · have h00 : X.1 0 0 ≠ 0 := by
          intro h00
          apply hX0
          rw [sl2_decompose X]
          simp [h00, h01, h10]
        have haH : X.1 0 0 • H ∈ I := by
          rw [sl2_decompose X] at hXI
          simpa [h01, h10] using! hXI
        have hH : H ∈ I := by
          have hs := I.smul_mem (X.1 0 0)⁻¹ haH
          simpa [smul_smul, h00] using! hs
        exact ⟨hH, (all_basis_mem_of_H_mem I hH).1,
          (all_basis_mem_of_H_mem I hH).2⟩
      · have h8F : (8 * X.1 1 0) • F ∈ I := by
          rw [← isolate_F X]
          exact I.sub_mem had2 (I.smul_mem 2 had1)
        have hF := F_mem_of_nonzero_multiple I
          (mul_ne_zero (by norm_num) h10) h8F
        exact ⟨(all_basis_mem_of_F_mem I hF).1,
          (all_basis_mem_of_F_mem I hF).2, hF⟩
    · have h8E : (8 * X.1 0 1) • E ∈ I := by
        rw [← isolate_E X]
        exact I.add_mem had2 (I.smul_mem 2 had1)
      have hE := E_mem_of_nonzero_multiple I
        (mul_ne_zero (by norm_num) h01) h8E
      exact ⟨(all_basis_mem_of_E_mem I hE).1, hE,
        (all_basis_mem_of_E_mem I hE).2⟩
  rw [eq_top_iff]
  intro Y _
  rw [sl2_decompose Y]
  exact I.add_mem (I.add_mem (I.smul_mem _ hHEF.1)
    (I.smul_mem _ hHEF.2.1)) (I.smul_mem _ hHEF.2.2)

theorem sl2Q_non_abelian : ¬ IsLieAbelian sl2Q := by
  exact LieAlgebra.SpecialLinear.sl_non_abelian (Fin 2) ℚ (by decide)

instance sl2Q_isSimple : LieAlgebra.IsSimple ℚ sl2Q where
  eq_bot_or_eq_top := sl2Q_ideal_eq_bot_or_top
  non_abelian := sl2Q_non_abelian

def rationalKillingForm (X Y : sl2Q) : ℚ :=
  4 * Matrix.trace (X.1 * Y.1)

/-- Lie-algebra form of SV3 for a rational semisimple adjoint group: each
nonzero rational factor has a positive Killing direction after passage to the
real Lie algebra, and hence is not compact. -/
def HasNoCompactRationalFactor : Prop :=
  ∀ I : LieIdeal ℚ sl2Q, I ≠ ⊥ →
    ∃ X : sl2Q, X ∈ I ∧ 0 < rationalKillingForm X X

theorem hasNoCompactRationalFactor : HasNoCompactRationalFactor := by
  intro I hI
  have htop : I = ⊤ := (sl2Q_ideal_eq_bot_or_top I).resolve_left hI
  refine ⟨H, ?_, ?_⟩
  · rw [htop]
    exact LieSubmodule.mem_top H
  · norm_num [rationalKillingForm, H, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]

end GL2DeligneAxioms

end VasiuICM
