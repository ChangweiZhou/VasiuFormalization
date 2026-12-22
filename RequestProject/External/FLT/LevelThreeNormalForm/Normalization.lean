/-
Copyright 2026 Anthropic PBC.
Adapted from anthropics/fermats-last-theorem, Apache-2.0.
Pinned commit: 6e837e75355538c7f80bab5b956861e86c4eacc2.
Upstream proof:
P2M/Sol/S_ModularCurve_IsLevelPStructure_existsUnique_variableChange_isNormalForm.lean
Upstream public statement:
Theorems/Thm_ModularCurve_IsLevelPStructure_existsUnique_variableChange_isNormalForm.lean
See third_party/fermats-last-theorem/LICENSE and NOTICE.
Modified 2026-10-10: retain only the genuine level-three branch, use the direct
commutative-ring discriminant proof of the tangent unit, narrow imports, and
remove the donor pipeline attributes. No additional hypothesis is introduced.
-/
import RequestProject.External.FLT.LevelThreeNormalForm.UnitTangent
import Lean.Elab.Tactic.Omega

/-!
# Unique normalization of genuine coordinate level-three structures

The marking is the donor's full coordinate level structure: both marked points
satisfy the curve and division equations, and both independence products are
units. The theorem constructs the variable change from these actual data and
`IsUnit (3 * W.Δ)`; normalization is never an input hypothesis.

This is a theorem about globally presented Weierstrass curves. Local
presentations of arbitrary elliptic families, descent, and compatibility with
the original Drinfeld group-scheme marking remain separate obligations.
-/

set_option autoImplicit false

universe u

namespace VasiuFLT.ModularCurve

namespace LevelNormalFormBody

open WeierstrassCurve Polynomial

variable {T : Type u} [CommRing T]

theorem eval_Ψ₃_variableChange (W : WeierstrassCurve T) (C : VariableChange T) (x : T) :
    (C • W).Ψ₃.eval (((C.u⁻¹ : Tˣ) : T) ^ 2 * (x - C.r)) =
      ((C.u⁻¹ : Tˣ) : T) ^ 8 * W.Ψ₃.eval x := by
  rw [eval_Ψ₃, eval_Ψ₃, WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_b₈]
  ring

theorem isUnit_sub_of_isUnit_indepElt (W : WeierstrassCurve T) {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) {x₀ x : T}
    (h : IsUnit (indepElt W ℓ x₀ x)) : IsUnit (x - x₀) := by
  unfold indepElt at h
  have h1 : 1 ∈ Finset.Icc 1 ((ℓ - 1) / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.mul_prod_erase _ _ h1] at h
  have h' := isUnit_of_mul_isUnit_left h
  simpa [WeierstrassCurve.ΨSq_one, WeierstrassCurve.Φ_one] using! h'

theorem isUnit_y_of_deuring (W : WeierstrassCurve T) {x y : T} (h2 : W.a₂ = 0) (h4 : W.a₄ = 0)
    (h6 : W.a₆ = 0) (heq : W.toAffine.Equation x y) (hx : IsUnit x) : IsUnit y := by
  simp only [WeierstrassCurve.Affine.equation_iff, h2, h4, h6] at heq
  have e : y * (y + W.a₁ * x + W.a₃) = x ^ 3 := by linear_combination heq
  have hu : IsUnit (y * (y + W.a₁ * x + W.a₃)) := by rw [e]; exact hx.pow 3
  exact isUnit_of_mul_isUnit_left hu

theorem forced (W : WeierstrassCurve T) (D : LevelPData T) (C : VariableChange T)
    (hx : (D.variableChange C).xP = 0) (hy : (D.variableChange C).yP = 0) (h4 : (C • W).a₄ = 0) :
    C.r = D.xP ∧ C.t = D.yP ∧
      C.s * (2 * D.yP + W.a₁ * D.xP + W.a₃) =
        W.a₄ + 2 * D.xP * W.a₂ + 3 * D.xP ^ 2 - D.yP * W.a₁ := by
  have hv : IsUnit (((C.u⁻¹ : Tˣ) : T)) := Units.isUnit _
  rw [LevelPData.variableChange_xP] at hx
  rw [LevelPData.variableChange_yP] at hy
  rw [WeierstrassCurve.variableChange_a₄] at h4
  have hx' := ((hv.pow 2).mul_right_eq_zero).mp hx
  have hy' := ((hv.pow 3).mul_right_eq_zero).mp hy
  have h4' := ((hv.pow 4).mul_right_eq_zero).mp h4
  have hr : C.r = D.xP := by linear_combination (-1 : T) * hx'
  have ht : C.t = D.yP := by linear_combination (-1 : T) * hy' - C.s * hx'
  refine ⟨hr, ht, ?_⟩
  rw [hr, ht] at h4'
  linear_combination (-1 : T) * h4'

theorem coeffs (W : WeierstrassCurve T) (D : LevelPData T) (heq : W.toAffine.Equation D.xP D.yP)
    (C : VariableChange T) (hr : C.r = D.xP) (ht : C.t = D.yP)
    (hs : C.s * (2 * D.yP + W.a₁ * D.xP + W.a₃) =
      W.a₄ + 2 * D.xP * W.a₂ + 3 * D.xP ^ 2 - D.yP * W.a₁) :
    (C • W).a₄ = 0 ∧ (C • W).a₆ = 0 ∧ (D.variableChange C).xP = 0 ∧ (D.variableChange C).yP = 0 ∧
      (C • W).a₂ = ((C.u⁻¹ : Tˣ) : T) ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * D.xP - C.s ^ 2) ∧
      (C • W).a₃ = ((C.u⁻¹ : Tˣ) : T) ^ 3 * (2 * D.yP + W.a₁ * D.xP + W.a₃) ∧
      (D.variableChange C).xQ = ((C.u⁻¹ : Tˣ) : T) ^ 2 * (D.xQ - D.xP) ∧
      (D.variableChange C).yQ = ((C.u⁻¹ : Tˣ) : T) ^ 3 * (D.yQ - C.s * (D.xQ - D.xP) - D.yP) := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.variableChange_a₄, hr, ht]
    linear_combination (-(((C.u⁻¹ : Tˣ) : T) ^ 4)) * hs
  · rw [WeierstrassCurve.variableChange_a₆, hr, ht]
    linear_combination (-(((C.u⁻¹ : Tˣ) : T) ^ 6)) * heq
  · rw [LevelPData.variableChange_xP, hr]
    ring
  · rw [LevelPData.variableChange_yP, hr, ht]
    ring
  · rw [WeierstrassCurve.variableChange_a₂, hr]
  · rw [WeierstrassCurve.variableChange_a₃, hr, ht]
    ring
  · rw [LevelPData.variableChange_xQ, hr]
  · rw [LevelPData.variableChange_yQ, hr, ht]

theorem eval_Ψ₃_eq (W : WeierstrassCurve T) (D : LevelPData T) (heq : W.toAffine.Equation D.xP D.yP)
    (σ : T) (hs : σ * (2 * D.yP + W.a₁ * D.xP + W.a₃) =
      W.a₄ + 2 * D.xP * W.a₂ + 3 * D.xP ^ 2 - D.yP * W.a₁) :
    W.Ψ₃.eval D.xP =
      (W.a₂ - σ * W.a₁ + 3 * D.xP - σ ^ 2) * (2 * D.yP + W.a₁ * D.xP + W.a₃) ^ 2 := by
  obtain ⟨h4, h6, -, -, h2, h3, -, -⟩ :=
    coeffs W D heq ⟨1, D.xP, σ, D.yP⟩ rfl rfl hs
  have h := eval_Ψ₃_variableChange W ⟨1, D.xP, σ, D.yP⟩ D.xP
  simp only [inv_one, Units.val_one, one_pow, one_mul, sub_self, mul_zero] at h h2 h3
  rw [← h, eval_Ψ₃]
  simp only [WeierstrassCurve.b₈, h4, h6, h2, h3]
  ring


end LevelNormalFormBody

open LevelNormalFormBody

/-- Every genuine coordinate level-three structure on an elliptic Weierstrass
curve has a unique normalizing change of variables. -/
theorem IsLevelPStructure.existsUnique_variableChange_isNormalForm_three
    {T : Type u} [CommRing T] (W : WeierstrassCurve T)
    (hu : IsUnit ((3 : T) * W.Δ)) (D : LevelPData T)
    (hD : IsLevelPStructure W 3 D) :
    ∃! C : WeierstrassCurve.VariableChange T, IsNormalForm 3 (C • W) (D.variableChange C) := by
  obtain ⟨ψu, hψu⟩ := isUnit_psi2_three W hu hD.equation_P
    (by
      have h := hD.preΨ_P
      rwa [show ((3 : ℕ) : ℤ) = 3 from rfl, WeierstrassCurve.preΨ_three] at h)
  have hψinv : (2 * D.yP + W.a₁ * D.xP + W.a₃) * ((ψu⁻¹ : Tˣ) : T) = 1 := by
    rw [← hψu, Units.mul_inv]
  have hσ : (W.a₄ + 2 * D.xP * W.a₂ + 3 * D.xP ^ 2 - D.yP * W.a₁) * ((ψu⁻¹ : Tˣ) : T) *
      (2 * D.yP + W.a₁ * D.xP + W.a₃) = W.a₄ + 2 * D.xP * W.a₂ + 3 * D.xP ^ 2 - D.yP * W.a₁ := by
    rw [← hψu, mul_assoc, Units.inv_mul, mul_one]
  generalize hσdef : (W.a₄ + 2 * D.xP * W.a₂ + 3 * D.xP ^ 2 - D.yP * W.a₁) * ((ψu⁻¹ : Tˣ) : T) = σ
    at hσ
  have hΨ₃ := eval_Ψ₃_eq W D hD.equation_P σ hσ

  have huniq : ∀ C : WeierstrassCurve.VariableChange T,
      (D.variableChange C).xP = 0 → (D.variableChange C).yP = 0 → (C • W).a₄ = 0 →
      C.r = D.xP ∧ C.t = D.yP ∧ C.s = σ := by
    intro C hx hy h4
    obtain ⟨hr, ht, hs⟩ := forced W D C hx hy h4
    refine ⟨hr, ht, ?_⟩
    have h0 : (C.s - σ) * (2 * D.yP + W.a₁ * D.xP + W.a₃) = 0 := by linear_combination hs - hσ
    rw [← hψu, Units.mul_left_eq_zero] at h0
    linear_combination h0
  have hpre : W.Ψ₃.eval D.xP = 0 := by
    have h := hD.preΨ_P
    rwa [show ((3 : ℕ) : ℤ) = 3 from rfl, WeierstrassCurve.preΨ_three] at h
  have hα : W.a₂ - σ * W.a₁ + 3 * D.xP - σ ^ 2 = 0 := by
    rw [hpre, ← hψu, eq_comm, ← Units.val_pow_eq_pow_val, Units.mul_left_eq_zero] at hΨ₃
    exact hΨ₃

  obtain ⟨xu, hxu⟩ := isUnit_sub_of_isUnit_indepElt W (le_refl 3) hD.isUnit_indepElt_PQ
  obtain ⟨h14, h16, -, -, h12, -, hxQ1, hyQ1⟩ :=
    coeffs W D hD.equation_P ⟨1, D.xP, σ, D.yP⟩ rfl rfl hσ
  simp only [inv_one, Units.val_one, one_pow, one_mul] at h12 hxQ1 hyQ1
  rw [hα] at h12
  have hyunit : IsUnit (D.yQ - σ * (D.xQ - D.xP) - D.yP) := by
    rw [← hyQ1]
    refine isUnit_y_of_deuring _ h12 h14 h16 (hD.equation_Q_variableChange _) ?_
    rw [hxQ1, ← hxu]
    exact Units.isUnit _
  obtain ⟨yu, hyu⟩ := hyunit
  have hyinv : (D.yQ - σ * (D.xQ - D.xP) - D.yP) * ((yu⁻¹ : Tˣ) : T) = 1 := by
    rw [← hyu, Units.mul_inv]

  have hv : ((xu * yu⁻¹ : Tˣ) : T) * (D.yQ - σ * (D.xQ - D.xP) - D.yP) = D.xQ - D.xP := by
    rw [Units.val_mul, ← hyu, mul_assoc, Units.inv_mul, mul_one, hxu]
  have hv' : ((xu * yu⁻¹ : Tˣ) : T) = (D.xQ - D.xP) * ((yu⁻¹ : Tˣ) : T) := by
    rw [Units.val_mul, hxu]
  refine ⟨⟨(xu * yu⁻¹)⁻¹, D.xP, σ, D.yP⟩, ?_, ?_⟩
  ·
    obtain ⟨h4, h6, hxP, hyP, h2, -, hxQ, hyQ⟩ :=
      coeffs W D hD.equation_P ⟨(xu * yu⁻¹)⁻¹, D.xP, σ, D.yP⟩ rfl rfl hσ
    rw [isNormalForm_three]
    refine ⟨?_, h4, h6, hxP, hyP, ?_⟩
    · rw [h2]
      dsimp only
      rw [hα, mul_zero]
    · rw [hxQ, hyQ]
      dsimp only
      rw [inv_inv]
      linear_combination (-(((xu * yu⁻¹ : Tˣ) : T) ^ 2)) * hv
  ·
    intro C hC
    rw [isNormalForm_three] at hC
    obtain ⟨-, h4, -, hx, hy, hq⟩ := hC
    obtain ⟨hr, ht, hs⟩ := huniq C hx hy h4
    obtain ⟨-, -, -, -, -, -, hxQ, hyQ⟩ :=
      coeffs W D hD.equation_P C hr ht (by rw [hs]; exact hσ)
    rw [hxQ, hyQ, hs] at hq
    have h0 : ((C.u⁻¹ : Tˣ) : T) ^ 2 *
        ((D.xQ - D.xP) - ((C.u⁻¹ : Tˣ) : T) * (D.yQ - σ * (D.xQ - D.xP) - D.yP)) = 0 := by
      linear_combination hq
    rw [← Units.val_pow_eq_pow_val, Units.mul_right_eq_zero] at h0
    have hvC : ((C.u⁻¹ : Tˣ) : T) = ((xu * yu⁻¹ : Tˣ) : T) := by
      rw [hv']
      linear_combination (-((yu⁻¹ : Tˣ) : T)) * h0 - ((C.u⁻¹ : Tˣ) : T) * hyinv
    have huC : C.u = (xu * yu⁻¹)⁻¹ := by
      rw [← inv_inv C.u, Units.ext hvC]
    exact WeierstrassCurve.VariableChange.ext huC hr hs ht

end VasiuFLT.ModularCurve

#print axioms VasiuFLT.ModularCurve.IsLevelPStructure.existsUnique_variableChange_isNormalForm_three

