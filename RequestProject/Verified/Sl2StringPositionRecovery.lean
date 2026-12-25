import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Recovery of positions in a based integral `sl₂` string

This file formalizes the local linear-algebra mechanism in corrected AE.3:
the kernels of powers of the actual raising and lowering operators recover every
individual position line of a bounded based `sl₂` string.
-/

namespace VasiuICM

open scoped BigOperators

universe uR uM

variable (R : Type uR) [CommRing R]
variable (M : Type uM) [AddCommGroup M] [Module R M]

/-- **Based `sl₂` string from corrected AE.3.**  The basis is indexed from the
lowest position to the highest.  The actual operators satisfy
`E vᵢ = aᵢ vᵢ₊₁` and `F vᵢ₊₁ = bᵢ vᵢ`; all adjacent coefficients are units.
No kernel or recovered-line assertion is stored in the data. -/
structure BasedSl2StringData where
  dimension : ℕ
  positiveDimension : 0 < dimension
  basis : Module.Basis (Fin dimension) R M
  E : Module.End R M
  F : Module.End R M
  H : Module.End R M
  raisingCoefficient : Fin (dimension - 1) → R
  loweringCoefficient : Fin (dimension - 1) → R
  raisingCoefficient_isUnit : ∀ i, IsUnit (raisingCoefficient i)
  loweringCoefficient_isUnit : ∀ i, IsUnit (loweringCoefficient i)
  E_action_succ : ∀ i : Fin (dimension - 1),
    E (basis ⟨i.val, by have := i.isLt; omega⟩) =
      raisingCoefficient i • basis ⟨i.val + 1, by have := i.isLt; omega⟩
  E_action_last : E (basis ⟨dimension - 1, by omega⟩) = 0
  F_action_zero : F (basis ⟨0, positiveDimension⟩) = 0
  F_action_succ : ∀ i : Fin (dimension - 1),
    F (basis ⟨i.val + 1, by have := i.isLt; omega⟩) =
      loweringCoefficient i • basis ⟨i.val, by have := i.isLt; omega⟩
  H_action : ∀ i, ∃ weight : R, H (basis i) = weight • basis i

namespace BasedSl2StringData

variable {R M} [Nontrivial R]

/-- The product of the adjacent raising coefficients traversed by `E^k` from
position `r`.  This is the coefficient in the explicit power formula. -/
noncomputable def raisingPowerCoefficient (D : BasedSl2StringData R M)
    (r : Fin D.dimension) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k,
    if h : r.val + j < D.dimension - 1 then
      D.raisingCoefficient ⟨r.val + j, h⟩ else 0

/-- The product of the adjacent lowering coefficients traversed by `F^k` from
position `r`. -/
noncomputable def loweringPowerCoefficient (D : BasedSl2StringData R M)
    (r : Fin D.dimension) (k : ℕ) : R :=
  ∏ j ∈ Finset.range k,
    if h : j < r.val then
      D.loweringCoefficient ⟨r.val - 1 - j, by omega⟩ else 0

/-- **Explicit `E`-power formula in the rank-one string of corrected AE.3.** -/
theorem E_pow_basis (D : BasedSl2StringData R M) (r : Fin D.dimension) (k : ℕ)
    (h : r.val + k < D.dimension) :
    (D.E ^ k) (D.basis r) = D.raisingPowerCoefficient r k •
      D.basis ⟨r.val + k, h⟩ := by
  induction k generalizing r with
  | zero =>
    simp [raisingPowerCoefficient]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hr : r.val < D.dimension - 1 := by omega
    rw [D.E_action_succ ⟨r.val, hr⟩]
    rw [map_smul]
    have hd : r.val + 1 < D.dimension := by omega
    have h2 : (Fin.mk (r.val + 1) hd).val + k < D.dimension := by simp; omega
    rw [ih ⟨r.val + 1, hd⟩ h2]
    have idx_eq : (⟨r.val + 1, hd⟩ : Fin D.dimension).val + k = r.val + (k + 1) := by simp; ring
    have h2' : r.val + (k + 1) < D.dimension := h
    simp [idx_eq]
    rw [smul_smul]
    have basis_eq : D.basis ⟨r.val + (k + 1), h2'⟩ = D.basis ⟨r.val + (k + 1), h⟩ := by rfl
    rw [basis_eq]
    congr 1
    unfold raisingPowerCoefficient
    rw [Finset.prod_range_succ']
    simp only [add_zero]
    rw [mul_comm]
    simp [hr]
    congr 1
    apply Finset.prod_congr rfl
    intro x _
    simp only [show r.val + 1 + x = r.val + (x + 1) by ring]

/-- **Exact endpoint vanishing criterion for powers of the raising operator.** -/
theorem E_pow_basis_eq_zero_iff (D : BasedSl2StringData R M)
    (r : Fin D.dimension) (k : ℕ) :
    (D.E ^ k) (D.basis r) = 0 ↔ D.dimension ≤ r.val + k := by
  have raisingPowerCoefficient_isUnit : ∀ (r : Fin D.dimension) (k : ℕ),
      r.val + k < D.dimension → IsUnit (D.raisingPowerCoefficient r k) := by
    intro r k hk
    simp only [raisingPowerCoefficient]
    have h : ∀ j ∈ Finset.range k, IsUnit (if h : r.val + j < D.dimension - 1
        then D.raisingCoefficient ⟨r.val + j, h⟩ else 0) := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hcond : r.val + j < D.dimension - 1 := by omega
      simp only [hcond, ↓reduceIte]
      exact D.raisingCoefficient_isUnit _
    have ih : ∀ m ≤ k, (∀ j ∈ Finset.range m, IsUnit (if h : r.val + j < D.dimension - 1
        then D.raisingCoefficient ⟨r.val + j, h⟩ else 0)) →
        IsUnit (∏ j ∈ Finset.range m, if h : r.val + j < D.dimension - 1
        then D.raisingCoefficient ⟨r.val + j, h⟩ else 0) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        intro hh
        rw [Finset.prod_range_succ]
        apply IsUnit.mul
        · exact ihm (Nat.le_of_succ_le hm) (fun j hj => hh j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
        · have hcond : r.val + m < D.dimension - 1 := by omega
          simp only [hcond, ↓reduceIte]
          exact D.raisingCoefficient_isUnit _
    exact ih k (le_refl k) h
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    rw [E_pow_basis D r k h'] at h
    have hunit := raisingPowerCoefficient_isUnit r k h'
    have hne : D.raisingPowerCoefficient r k ≠ 0 := hunit.ne_zero
    have hli := D.basis.linearIndependent
    have := Fintype.linearIndependent_iff.mp hli (fun i => if i = ⟨r.val + k, h'⟩ then D.raisingPowerCoefficient r k else 0)
    simp_all
  · intro h
    have hge : D.dimension - r.val ≤ k := by omega
    -- First show E^(D.dimension - r.val) (basis r) = 0
    have hbase : (D.E ^ (D.dimension - r.val)) (D.basis r) = 0 := by
      have hpos : 0 < D.dimension - r.val := by omega
      have hsplit : D.dimension - r.val = (D.dimension - r.val - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      rw [hsplit, pow_succ', Module.End.mul_apply]
      have hk : r.val + (D.dimension - r.val - 1) = D.dimension - 1 := by omega
      have hlt : r.val + (D.dimension - r.val - 1) < D.dimension := by omega
      rw [E_pow_basis D r (D.dimension - r.val - 1) hlt]
      simp only [hk]
      rw [map_smul, E_action_last, smul_zero]
    -- Then for any k ≥ D.dimension - r.val, E^k = E^(k - (D.dimension - r.val)) ○ E^(D.dimension - r.val)
    have : k = (k - (D.dimension - r.val)) + (D.dimension - r.val) := (Nat.sub_add_cancel hge).symm
    rw [this, pow_add, Module.End.mul_apply]
    simp [hbase]

/-- **Explicit `F`-power formula in the rank-one string of corrected AE.3.** -/
theorem F_pow_basis (D : BasedSl2StringData R M) (r : Fin D.dimension) (k : ℕ)
    (h : k ≤ r.val) :
    (D.F ^ k) (D.basis r) = D.loweringPowerCoefficient r k •
      D.basis ⟨r.val - k, by omega⟩ := by
  induction k generalizing r with
  | zero =>
    simp [loweringPowerCoefficient]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hr : r.val > 0 := by omega
    have hFa : D.F (D.basis r) = D.loweringCoefficient ⟨r.val - 1, by omega⟩ • D.basis ⟨r.val - 1, by omega⟩ := by
      have hr_eq : r.val = r.val - 1 + 1 := by omega
      have : r = ⟨r.val - 1 + 1, by omega⟩ := Fin.ext hr_eq
      conv_lhs => rw [this, D.F_action_succ ⟨r.val - 1, by omega⟩]
    rw [hFa, map_smul]
    have hprev : k ≤ r.val - 1 := by omega
    have hFa_inner : (D.F ^ k) (D.basis ⟨r.val - 1, by omega⟩) = D.loweringPowerCoefficient ⟨r.val - 1, by omega⟩ k • D.basis ⟨(r.val - 1) - k, by omega⟩ := ih ⟨r.val - 1, by omega⟩ hprev
    rw [hFa_inner]
    rw [smul_smul]
    congr 1
    all_goals try trivial
    all_goals try simp
    unfold loweringPowerCoefficient
    rw [Finset.prod_range_succ']
    simp [hr]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    simp only [Finset.mem_range] at hx
    have hx' : x < r.val - 1 := Nat.lt_of_lt_of_le hx hprev
    have h2x : x + 1 < r.val := by omega
    simp [hx', h2x]
    congr 1 <;> simp [Fin.val_mk] <;> omega
    congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega

/-- **Exact endpoint vanishing criterion for powers of the lowering operator.** -/
theorem F_pow_basis_eq_zero_iff (D : BasedSl2StringData R M)
    (r : Fin D.dimension) (k : ℕ) :
    (D.F ^ k) (D.basis r) = 0 ↔ r.val < k := by
  constructor
  · intro h
    by_contra hnk
    push_neg at hnk
    -- When k ≤ r.val, F_pow_basis gives a nonzero result
    have hne := F_pow_basis D r k hnk
    rw [hne] at h
    -- loweringPowerCoefficient is a product of units, hence a unit
    have hcoeff : IsUnit (D.loweringPowerCoefficient r k) := by
      show IsUnit (∏ j ∈ Finset.range k, if h : j < r.val then D.loweringCoefficient ⟨r.val - 1 - j, by omega⟩ else 0)
      have : ∀ (s : Finset ℕ), (∀ j ∈ s, IsUnit (if h : j < r.val then D.loweringCoefficient ⟨r.val - 1 - j, by omega⟩ else 0)) → IsUnit (∏ j ∈ s, if h : j < r.val then D.loweringCoefficient ⟨r.val - 1 - j, by omega⟩ else 0) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact IsUnit.mul (hs _ (Finset.mem_insert_self _ _)) (ih (fun j hj => hs _ (Finset.mem_insert_of_mem hj)))
      apply this
      intro j hj
      simp at hj
      have hj_lt : j < r.val := Nat.lt_of_lt_of_le hj hnk
      simp [hj_lt]
      exact D.loweringCoefficient_isUnit _
    -- Now use hcoeff to derive a contradiction from h
    have hbasis : D.basis ⟨r.val - k, by omega⟩ ≠ 0 := D.basis.ne_zero _
    obtain ⟨u, hu⟩ := hcoeff
    rw [← hu] at h
    have : u⁻¹ • (u • D.basis ⟨r.val - k, by omega⟩) = u⁻¹ • 0 := congr_arg _ h
    simp at this
    exact hbasis this
  · intro h
    -- Need to show: F^k (basis r) = 0 when r.val < k
    -- Since k > r.val, we have F^(r.val + 1) (basis r) = 0, and thus F^k (basis r) = 0
    have hlt : r.val + 1 ≤ k := h
    -- First prove that F^(r.val + 1) (basis r) = 0
    have key : (D.F ^ (r.val + 1)) (D.basis r) = 0 := by
      -- Induction on position: F^(i+1) (basis ⟨i, ...⟩) = 0 for all i < dimension
      have h_ind : ∀ i : Fin D.dimension, (D.F ^ (i.val + 1)) (D.basis i) = 0 := by
        intro ⟨i, hi⟩
        induction i with
        | zero =>
          simp [D.F_action_zero]
        | succ n ih =>
          have hle : n + 1 < D.dimension := hi
          have hn : n < D.dimension - 1 := by omega
          have hn' : n + 1 < D.dimension := by omega
          rw [pow_succ, Module.End.mul_apply]
          rw [D.F_action_succ ⟨n, hn⟩]
          have hi' : n < D.dimension := by omega
          have ih' := ih hi'
          rw [LinearMap.map_smul]
          rw [ih']
          simp
      exact h_ind r
    rw [← Nat.sub_add_cancel hlt, pow_add]
    simp [key]

/-- The upper tail of the based string beginning at position `r`. -/
noncomputable def upperTail (D : BasedSl2StringData R M) (r : Fin D.dimension) : Submodule R M :=
  Submodule.span R (D.basis '' {i | r.val ≤ i.val})

/-- The lower tail of the based string ending at position `r`. -/
noncomputable def lowerTail (D : BasedSl2StringData R M) (r : Fin D.dimension) : Submodule R M :=
  Submodule.span R (D.basis '' {i | i.val ≤ r.val})

/-- **Exact raising-kernel filtration in the rank-one string of corrected
AE.3.**  Unit adjacent coefficients give the reverse inclusion. -/
theorem ker_E_pow (D : BasedSl2StringData R M) (r : Fin D.dimension) :
    LinearMap.ker (D.E ^ (D.dimension - r.val)) = D.upperTail r := by
  apply le_antisymm
  · -- ker ⊆ upperTail
    intro m hm
    rw [upperTail]
    -- Express m in terms of the basis
    have hm' : m = ∑ i, (D.basis.repr m i) • D.basis i := by
      rw [D.basis.sum_repr m]
    rw [hm']
    -- We need to show that coefficients for i.val < r.val are zero
    apply Submodule.sum_mem
    intro i _
    by_cases hi : r.val ≤ i.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hi' : i.val < r.val := lt_of_not_ge hi
      -- Need to show coefficient is zero
      have hcoeff : (D.basis.repr m) i = 0 := by
        -- From hm, we have E^(dimension - r.val) m = 0
        have hmker : (D.E ^ (D.dimension - r.val)) m = 0 := LinearMap.mem_ker.mp hm
        -- Substitute m = ∑ c_j • basis j
        rw [hm'] at hmker
        rw [map_sum] at hmker
        simp only [LinearMap.map_smul] at hmker
        -- Apply the dual basis to extract the coefficient of basis ⟨i.val + (dimension - r.val), ...⟩
        have hbound : i.val + (D.dimension - r.val) < D.dimension := by omega
        let j : Fin D.dimension := ⟨i.val + (D.dimension - r.val), hbound⟩
        -- Apply repr to both sides
        have hmker' : D.basis.repr (∑ x, (D.basis.repr m) x • (D.E ^ (D.dimension - r.val)) (D.basis x)) = D.basis.repr 0 := by
          rw [hmker]
        rw [map_sum] at hmker'
        rw [map_zero] at hmker'
        simp only [LinearEquiv.map_smul] at hmker'
        -- Now hmker' : ∑ x, (D.basis.repr m) x • D.basis.repr ((D.E ^ (D.dimension - r.val)) (D.basis x)) = 0
        -- Evaluate at index j = i.val + (dimension - r.val)
        have hj := congr_arg (fun f => f j) hmker'
        simp only [Finsupp.zero_apply] at hj
        -- For each x, (D.E ^ k) (D.basis x) = either 0 or raisingCoeff • basis ⟨x.val + k, ...⟩
        -- So repr of that is either 0 or raisingCoeff • single ⟨x.val + k, ...⟩ 1
        -- At position j = i.val + k, only x = i contributes
        have key : ∀ x : Fin D.dimension,
            D.basis.repr ((D.E ^ (D.dimension - r.val)) (D.basis x)) j =
              if x.val + (D.dimension - r.val) < D.dimension ∧ x = i then
                D.raisingPowerCoefficient x (D.dimension - r.val)
              else 0 := by
          intro x
          by_cases h : x.val + (D.dimension - r.val) < D.dimension
          · -- x.val + k < dimension, use E_pow_basis
            rw [E_pow_basis D x (D.dimension - r.val) h]
            simp only [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
            -- D.basis.repr (D.basis ⟨x.val + k, h⟩) = Finsupp.single ⟨x.val + k, h⟩ 1
            have hrepr : D.basis.repr (D.basis ⟨x.val + (D.dimension - r.val), h⟩) = Finsupp.single ⟨x.val + (D.dimension - r.val), h⟩ 1 := by
              rw [Module.Basis.repr_self]
            rw [hrepr]
            -- Now we need: raisingCoeff * (Finsupp.single ⟨x.val + k, h⟩ 1) j = if x = i then raisingCoeff else 0
            by_cases hxi : x = i
            · subst hxi
              simp only [Finsupp.single_apply]
              -- ⟨x.val + ..., h⟩ = j since both have value x.val + (dimension - r.val)
              have heq : ⟨x.val + (D.dimension - r.val), h⟩ = j := Fin.ext rfl
              simp [heq]
              exact fun h' => absurd h' (Nat.not_le.mpr h)
            · simp [Finsupp.single_apply]
              -- j ≠ ⟨x.val + ..., h⟩ since x ≠ i implies x.val ≠ i.val
              simp [hxi]
              -- If ⟨x.val + ..., h⟩ = j then x = i, contradiction
              intro heq
              have hval : x.val + (D.dimension - r.val) = i.val + (D.dimension - r.val) := by
                have := congr_arg Fin.val heq
                simp at this
                have hjv : (j : ℕ) = i.val + (D.dimension - r.val) := rfl
                omega
              exact absurd (Fin.ext (by omega)) hxi
          · -- x.val + k ≥ dimension, E^k(basis x) = 0
            push_neg at h
            have hzero : (D.E ^ (D.dimension - r.val)) (D.basis x) = 0 := by
              rw [E_pow_basis_eq_zero_iff D x (D.dimension - r.val)]
              omega
            simp [hzero]
            -- LHS = 0 (condition x.val + k < dimension is false)
            -- RHS = 0 (condition x.val + k < dimension ∧ x = i is false)
            simp [h]
        -- Rewrite hj using key
        simp [Finset.sum_apply] at hj
        -- hj should now be: ∑ x, ((D.basis.repr m) x • D.basis.repr ((D.E ^ k) (D.basis x))) j = 0
        -- Now rewrite using key
        simp only [key] at hj
        -- hj is now: ∑ x, (D.basis.repr m) x • (if x.val + k < dim ∧ x = i then raisingCoeff else 0) = 0
        -- Simplify: smul of scalar with if-then-else in a ring is mul
        have hj' : ∑ x : Fin D.dimension, (D.basis.repr m) x • (if x.val + (D.dimension - r.val) < D.dimension ∧ x = i then D.raisingPowerCoefficient x (D.dimension - r.val) else 0) = 0 := hj
        -- Simplify: only x = i contributes
        rw [Finset.sum_eq_single i] at hj'
        · simp only [and_self, hbound, ite_true] at hj'
          -- hj' : (D.basis.repr m) i • raisingPowerCoeff i k = 0
          -- raisingPowerCoeff is a product of units, hence a unit
          have hunits : IsUnit (D.raisingPowerCoefficient i (D.dimension - r.val)) := by
            -- Prove by strong induction that for all n ≤ D.dimension - r.val, the product up to n is a unit
            have h : ∀ n ≤ D.dimension - r.val, IsUnit (∏ j ∈ Finset.range n,
                if h : i.val + j < D.dimension - 1 then D.raisingCoefficient ⟨i.val + j, h⟩ else 0) := by
              intro n
              induction n with
              | zero => simp [raisingPowerCoefficient]
              | succ n ih =>
                intro hn
                unfold raisingPowerCoefficient at *
                rw [Finset.prod_range_succ, mul_comm]
                apply IsUnit.mul
                · have hn' : n + 1 ≤ D.dimension - r.val := hn
                  have hbound : i.val + n < D.dimension - 1 := by omega
                  simp [hbound]
                  exact D.raisingCoefficient_isUnit ⟨i.val + n, hbound⟩
                · exact ih (by omega)
            exact h _ (le_refl _)
          -- If c • u = 0 and u is a unit, then c = 0
          simp only [smul_eq_mul] at hj'
          exact hunits.mul_left_eq_zero.mp hj'
        · intro j _ hj_ne_i
          simp [hj_ne_i]
        · intro hi_i
          exact absurd (Finset.mem_univ i) hi_i
      simp [hcoeff]
  · -- upperTail ⊆ ker
    rw [upperTail]
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with ⟨i, hi, rfl⟩
    simp [LinearMap.mem_ker, E_pow_basis_eq_zero_iff D i (D.dimension - r.val)]
    have : r.val ≤ i.val := hi
    omega

/-- **Exact lowering-kernel filtration in the rank-one string of corrected
AE.3.**  Unit adjacent coefficients give the reverse inclusion. -/
theorem ker_F_pow (D : BasedSl2StringData R M) (r : Fin D.dimension) :
    LinearMap.ker (D.F ^ (r.val + 1)) = D.lowerTail r := by
  apply le_antisymm
  · -- ker ⊆ lowerTail
    intro m hm
    rw [lowerTail]
    -- Express m in terms of the basis
    have hm' : m = ∑ i, (D.basis.repr m i) • D.basis i := by
      rw [D.basis.sum_repr m]
    rw [hm']
    -- We need to show that coefficients for i.val > r.val are zero
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val ≤ r.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hi' : i.val > r.val := lt_of_not_ge hi
      -- Need to show coefficient is zero
      have hcoeff : (D.basis.repr m) i = 0 := by
        -- From hm, we have F^(r.val + 1) m = 0
        have hmker : (D.F ^ (r.val + 1)) m = 0 := LinearMap.mem_ker.mp hm
        -- Substitute m = ∑ c_j • basis j
        rw [hm'] at hmker
        rw [map_sum] at hmker
        simp only [LinearMap.map_smul] at hmker
        -- Apply the dual basis to extract the coefficient of basis ⟨i.val - (r.val + 1), ...⟩
        have hbound : r.val + 1 ≤ i.val := hi'
        have hbound' : i.val - (r.val + 1) < D.dimension := by omega
        let j : Fin D.dimension := ⟨i.val - (r.val + 1), hbound'⟩
        -- Apply repr to both sides
        have hmker' : D.basis.repr (∑ x, (D.basis.repr m) x • (D.F ^ (r.val + 1)) (D.basis x)) = D.basis.repr 0 := by
          rw [hmker]
        rw [map_sum] at hmker'
        rw [map_zero] at hmker'
        simp only [LinearEquiv.map_smul] at hmker'
        -- Now hmker' : ∑ x, (D.basis.repr m) x • D.basis.repr ((D.F ^ (r.val + 1)) (D.basis x)) = 0
        -- Evaluate at index j = i.val - (r.val + 1)
        have hj := congr_arg (fun f => f j) hmker'
        simp only [Finsupp.zero_apply] at hj
        -- For each x, (D.F ^ k) (D.basis x) = either 0 or loweringCoeff • basis ⟨x.val - k, ...⟩
        -- So repr of that is either 0 or loweringCoeff • single ⟨x.val - k, ...⟩ 1
        -- At position j = i.val - (r.val + 1), only x = i contributes
        have key : ∀ x : Fin D.dimension,
            D.basis.repr ((D.F ^ (r.val + 1)) (D.basis x)) j =
              if x.val ≥ r.val + 1 ∧ x = i then
                D.loweringPowerCoefficient x (r.val + 1)
              else 0 := by
          intro x
          by_cases h : r.val + 1 ≤ x.val
          · -- r.val + 1 ≤ x.val, use F_pow_basis
            have hle : r.val + 1 ≤ x.val := h
            rw [F_pow_basis D x (r.val + 1) hle]
            simp only [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
            -- D.basis.repr (D.basis ⟨x.val - (r.val + 1), _⟩) = Finsupp.single ⟨x.val - (r.val + 1), _⟩ 1
            have hrepr : D.basis.repr (D.basis ⟨x.val - (r.val + 1), by omega⟩) = Finsupp.single ⟨x.val - (r.val + 1), by omega⟩ 1 := by
              rw [Module.Basis.repr_self]
            rw [hrepr]
            -- Now we need: loweringCoeff * (Finsupp.single ⟨x.val - (r.val + 1), _⟩ 1) j = if x = i then loweringCoeff else 0
            by_cases hxi : x = i
            · subst hxi
              simp only [Finsupp.single_apply]
              have heq : ⟨x.val - (r.val + 1), by omega⟩ = j := Fin.ext rfl
              rw [heq]
              have hcond : x.val ≥ r.val + 1 := by omega
              simp [hcond]
            · simp only [Finsupp.single_apply]
              have hneq : (⟨x.val - (r.val + 1), by omega⟩ : Fin D.dimension) ≠ j := by
                intro hval
                have hval' := congr_arg Fin.val hval
                simp only [Fin.val_mk] at hval'
                -- hval' : x.val - (r.val + 1) = i.val - (r.val + 1)
                -- We know x.val ≥ r.val + 1 (from h) and i.val ≥ r.val + 1 (from hbound)
                have hx_ge : x.val ≥ r.val + 1 := h
                have hi_ge : i.val ≥ r.val + 1 := hbound
                have hx_eq_i : x.val = i.val := by
                  have hx' : x.val = (r.val + 1) + (x.val - (r.val + 1)) := (Nat.add_sub_of_le hx_ge).symm
                  have hi' : i.val = (r.val + 1) + (i.val - (r.val + 1)) := (Nat.add_sub_of_le hi_ge).symm
                  rw [hx', hi', hval']
                exact hxi (Fin.ext hx_eq_i)
              rw [if_neg (Ne.symm hneq), mul_zero]
              have hcond : ¬(x.val ≥ r.val + 1 ∧ x = i) := fun ⟨_, hxeq⟩ => hxi hxeq
              rw [if_neg hcond]
          · -- r.val + 1 > x.val, F^(r.val + 1)(basis x) = 0
            push_neg at h
            have hzero : (D.F ^ (r.val + 1)) (D.basis x) = 0 := by
              rw [F_pow_basis_eq_zero_iff D x (r.val + 1)]
              omega
            rw [hzero]
            have hcond : ¬(x.val ≥ r.val + 1 ∧ x = i) := fun ⟨hc, _⟩ => Nat.not_le.mpr h hc
            rw [if_neg hcond]
            simp
        -- Rewrite hj using key
        simp [Finset.sum_apply] at hj
        simp only [key] at hj
        -- hj is now: ∑ x, (D.basis.repr m) x • (if x.val ≥ r.val + 1 ∧ x = i then loweringCoeff else 0) = 0
        -- Simplify: only x = i contributes
        rw [Finset.sum_eq_single i] at hj
        · simp only [and_self, hbound, ite_true] at hj
          -- hj : (D.basis.repr m) i • loweringPowerCoeff i k = 0
          have hunits : IsUnit (D.loweringPowerCoefficient i (r.val + 1)) := by
            unfold loweringPowerCoefficient
            have : ∀ (s : Finset ℕ), (∀ j ∈ s, IsUnit (if h : j < i.val then D.loweringCoefficient ⟨i.val - 1 - j, by omega⟩ else 0)) → IsUnit (∏ j ∈ s, if h : j < i.val then D.loweringCoefficient ⟨i.val - 1 - j, by omega⟩ else 0) := by
              intro s hs
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha]
                exact IsUnit.mul (hs _ (Finset.mem_insert_self _ _)) (ih (fun j hj => hs _ (Finset.mem_insert_of_mem hj)))
            exact this _ (fun j hj => by
              have hj' : j < i.val := by
                simp at hj
                omega
              simp [dif_pos hj']
              exact D.loweringCoefficient_isUnit ⟨i.val - 1 - j, by omega⟩)
          exact hunits.mul_left_eq_zero.mp hj
        · intro j _ hj_ne_i
          simp [hj_ne_i]
        · intro hi_i
          exact absurd (Finset.mem_univ i) hi_i
      simp [hcoeff]
  · -- lowerTail ⊆ ker
    rw [lowerTail]
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with ⟨i, hi, rfl⟩
    simp [LinearMap.mem_ker, F_pow_basis_eq_zero_iff D i (r.val + 1)]
    have : i.val ≤ r.val := hi
    omega

/-- **Operator-defined candidate for position `r` in corrected AE.3.**  It is
the intersection of one raising and one lowering kernel and uses no stored
weight or line decomposition. -/
def positionSubmodule (D : BasedSl2StringData R M) (r : Fin D.dimension) :
    Submodule R M :=
  LinearMap.ker (D.E ^ (D.dimension - r.val)) ⊓
    LinearMap.ker (D.F ^ (r.val + 1))

/-- **Recovery of one rank-one string position from actual `E,F` operators.**
The operator-defined intersection is exactly the span of its basis vector. -/
theorem positionSubmodule_eq_span_singleton
    (D : BasedSl2StringData R M) (r : Fin D.dimension) :
    D.positionSubmodule r = Submodule.span R {D.basis r} := by
  rw [positionSubmodule, ker_E_pow, ker_F_pow]
  apply le_antisymm
  · -- upperTail r ⊓ lowerTail r ⊆ span R {D.basis r}
    intro m hm
    have hm_upper : m ∈ D.upperTail r := hm.1
    have hm_lower : m ∈ D.lowerTail r := hm.2
    -- m ∈ upperTail r means m is a linear combination of basis elements at positions ≥ r
    -- m ∈ lowerTail r means m is a linear combination of basis elements at positions ≤ r
    -- By linear independence, m must be a multiple of D.basis r
    have hsum : m = ∑ i, (D.basis.repr m) i • D.basis i := (D.basis.sum_repr m).symm
    -- Use linear independence: if m is in the span of a subset of basis,
    -- then its representation is supported on that subset
    have hcoeff_upper : ∀ i, i.val < r.val → (D.basis.repr m) i = 0 := by
      intro i hi
      rw [upperTail] at hm_upper
      -- m ∈ span R (basis '' {j | r.val ≤ j.val})
      -- Use: span of subset of basis = elements with repr supported on that subset
      have key : ∀ s ∈ Submodule.span R (D.basis '' {j | r.val ≤ j.val}),
          ∀ i, i.val < r.val → (D.basis.repr s) i = 0 := by
        intro s hs i hi
        induction hs using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨j, hj, rfl⟩
          simp [Module.Basis.repr_self]
          apply Finsupp.single_eq_of_ne
          intro heq
          have hj' : r.val ≤ j.val := hj
          omega
        | zero => simp
        | add u v hu hv ihu ihv =>
          simp [LinearEquiv.map_add]
          rw [ihu, ihv]
          simp
        | smul c u hu ih =>
          change (D.basis.repr (c • u)) i = 0
          simp
          rw [ih]
          simp
      exact key m hm_upper i hi
    have hcoeff_lower : ∀ i, r.val < i.val → (D.basis.repr m) i = 0 := by
      intro i hi
      rw [lowerTail] at hm_lower
      have key : ∀ s ∈ Submodule.span R (D.basis '' {j | j.val ≤ r.val}),
          ∀ i, r.val < i.val → (D.basis.repr s) i = 0 := by
        intro s hs i hi
        induction hs using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨j, hj, rfl⟩
          simp [Module.Basis.repr_self]
          apply Finsupp.single_eq_of_ne
          intro heq
          have hj' : j.val ≤ r.val := hj
          omega
        | zero => simp
        | add u v hu hv ihu ihv =>
          simp [LinearEquiv.map_add]
          rw [ihu, ihv]
          simp
        | smul c u hu ih =>
          change (D.basis.repr (c • u)) i = 0
          simp
          rw [ih]
          simp
      exact key m hm_lower i hi
    rw [hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases hlt : i.val < r.val
    · simp [hcoeff_upper i hlt]
    · by_cases hgt : r.val < i.val
      · simp [hcoeff_lower i hgt]
      · have heq : i = r := by ext; omega
        simp [heq]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · -- span R {D.basis r} ⊆ upperTail r ⊓ lowerTail r
    apply Submodule.span_le.mpr
    intro x hx
    simp at hx
    rw [hx]
    constructor
    · apply Submodule.subset_span
      exact ⟨r, by simp, rfl⟩
    · apply Submodule.subset_span
      exact ⟨r, by simp, rfl⟩

/-- **Recovered direct-sum decomposition of a based `sl₂` string in corrected
AE.3.**  The product of the operator-defined position lines maps isomorphically
to the original module by summing its components. -/
noncomputable def sl2String_positionDecomposition
    (D : BasedSl2StringData R M) :
    ((r : Fin D.dimension) → D.positionSubmodule r) ≃ₗ[R] M := by
  have h1 := positionSubmodule_eq_span_singleton D
  -- Forward: sum the components
  let toFun : ((r : Fin D.dimension) → D.positionSubmodule r) →ₗ[R] M :=
    { toFun := fun f => ∑ r, (f r : M),
      map_add' := by simp [Finset.sum_add_distrib],
      map_smul' := fun m x => by simp [Pi.smul_apply, Finset.smul_sum] }
  -- Backward: decompose using equivFun
  let invFun : M →ₗ[R] ((r : Fin D.dimension) → D.positionSubmodule r) :=
    { toFun := fun m => fun r => ⟨(D.basis.equivFun m r) • D.basis r, by
        rw [h1 r]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩,
      map_add' := by
        intro m n
        funext r
        simp [Pi.add_apply]
        module,
      map_smul' := by
        intro c m
        funext r
        simp [Pi.smul_apply, smul_smul] }
  have right_inv : invFun ∘ₗ toFun = LinearMap.id := LinearMap.ext (by
    intro f
    simp only [LinearMap.comp_apply, LinearMap.id_coe]
    funext (i : Fin D.dimension)
    simp only [toFun, invFun, LinearMap.comp_apply, LinearMap.id_coe]
    -- We need to show that (invFun (∑ r, f r)) i = f i
    -- f i is in positionSubmodule i = R ∙ D.basis i
    have hfi : ∃ c : R, (f i : M) = c • D.basis i := by
      have hmem := (f i : D.positionSubmodule i).2
      simp_rw [h1 i] at hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hfi
    -- Need: (equivFun (∑ r, f r) i) • D.basis i = f i = c • D.basis i
    have equivFun_smul_basis : ∀ (j : Fin D.dimension) (c : R),
        D.basis.equivFun (c • D.basis j) = fun k => if k = j then c else 0 := by
      intro j c
      ext k
      rw [D.basis.equivFun_apply]
      simp [Finsupp.single_apply, eq_comm]
    ext
    show D.basis.equivFun (∑ r, (f r : M)) i • D.basis i = (f i : M)
    rw [hc]
    have equivFun_sum : D.basis.equivFun (∑ r, (f r : M)) = ∑ r, D.basis.equivFun (f r : M) := by
      rw [map_sum]
    rw [equivFun_sum]

    -- Evaluate at index i: (∑ r, equivFun (f r)) i = equivFun (f i) i
    have sum_at_i : (∑ r, D.basis.equivFun (f r : M)) i = D.basis.equivFun (f i : M) i := by
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · intro b _ hbi
        -- f b ∈ positionSubmodule b = R ∙ D.basis b
        have hfb : ∃ cb : R, (f b : M) = cb • D.basis b := by
          have hmem := (f b : D.positionSubmodule b).2
          simp_rw [h1 b] at hmem
          obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.mp hmem
          exact ⟨cb, hcb.symm⟩
        obtain ⟨cb, hcb⟩ := hfb
        rw [hcb, equivFun_smul_basis]
        show (if i = b then cb else 0) = 0
        have hbi' : i ≠ b := by tauto
        simp [hbi']
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [sum_at_i, hc, equivFun_smul_basis]
    simp)
  have left_inv : toFun ∘ₗ invFun = LinearMap.id := by
    ext m
    simp only [toFun, invFun, LinearMap.comp_apply, LinearMap.id_coe]
    simp_all
  exact { toFun := toFun, invFun := invFun, map_add' := toFun.map_add, map_smul' := toFun.map_smul,
          left_inv := fun f => LinearMap.congr_fun right_inv f,
          right_inv := fun m => LinearMap.congr_fun left_inv m }

end BasedSl2StringData
end VasiuICM

#print axioms VasiuICM.BasedSl2StringData.E_pow_basis
#print axioms VasiuICM.BasedSl2StringData.E_pow_basis_eq_zero_iff
#print axioms VasiuICM.BasedSl2StringData.F_pow_basis
#print axioms VasiuICM.BasedSl2StringData.F_pow_basis_eq_zero_iff
#print axioms VasiuICM.BasedSl2StringData.ker_E_pow
#print axioms VasiuICM.BasedSl2StringData.ker_F_pow
#print axioms VasiuICM.BasedSl2StringData.positionSubmodule_eq_span_singleton
#print axioms VasiuICM.BasedSl2StringData.sl2String_positionDecomposition
