import RequestProject.Vasiu.StandardModularGL2FiniteAdeleLevel

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Principal congruence levels for the modular `GL₂`

This file constructs the actual principal congruence subgroup inside the
represented integral `GL₂(A_f)` level.  Congruence modulo `N` means that every
entry of `g - 1` is `N` times an integral finite adele.  Closure under inversion
is proved from `g⁻¹ - 1 = -g⁻¹(g - 1)`; neatness for `N ≥ 3` is deliberately a
later arithmetic theorem rather than a field of the definition.
-/

namespace VasiuICM

open GeneralLinearCoordinate

namespace RationalFiniteAdeleIntegralSet

theorem neg_mem {x : RationalFiniteAdeleRing}
    (hx : x ∈ rationalFiniteAdeleIntegralSet) :
    -x ∈ rationalFiniteAdeleIntegralSet := by
  rw [mem_iff] at hx ⊢
  intro v
  exact (v.adicCompletionIntegers ℚ).neg_mem (x v) (hx v)

end RationalFiniteAdeleIntegralSet

/-- An integral finite-adele multiple of the integer `N`. -/
def finiteAdeleIntegralMultiple (N : ℕ) (x : RationalFiniteAdeleRing) : Prop :=
  ∃ a : RationalFiniteAdeleRing,
    a ∈ rationalFiniteAdeleIntegralSet ∧ x = (N : RationalFiniteAdeleRing) * a

namespace FiniteAdeleIntegralMultiple

theorem zero (N : ℕ) : finiteAdeleIntegralMultiple N 0 := by
  exact ⟨0, RationalFiniteAdeleIntegralSet.zero_mem, by simp⟩

theorem add {N : ℕ} {x y : RationalFiniteAdeleRing}
    (hx : finiteAdeleIntegralMultiple N x)
    (hy : finiteAdeleIntegralMultiple N y) :
    finiteAdeleIntegralMultiple N (x + y) := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact ⟨a + b, RationalFiniteAdeleIntegralSet.add_mem ha hb, by ring⟩

theorem neg {N : ℕ} {x : RationalFiniteAdeleRing}
    (hx : finiteAdeleIntegralMultiple N x) :
    finiteAdeleIntegralMultiple N (-x) := by
  rcases hx with ⟨a, ha, rfl⟩
  exact ⟨-a, RationalFiniteAdeleIntegralSet.neg_mem ha, by ring⟩

theorem mul_left {N : ℕ} {x y : RationalFiniteAdeleRing}
    (hx : x ∈ rationalFiniteAdeleIntegralSet)
    (hy : finiteAdeleIntegralMultiple N y) :
    finiteAdeleIntegralMultiple N (x * y) := by
  rcases hy with ⟨a, ha, rfl⟩
  exact ⟨x * a, RationalFiniteAdeleIntegralSet.mul_mem hx ha, by ring⟩

theorem mul_right {N : ℕ} {x y : RationalFiniteAdeleRing}
    (hx : finiteAdeleIntegralMultiple N x)
    (hy : y ∈ rationalFiniteAdeleIntegralSet) :
    finiteAdeleIntegralMultiple N (x * y) := by
  simpa [mul_comm] using! mul_left hy hx

theorem sum_fin_two {N : ℕ} {f : Fin 2 → RationalFiniteAdeleRing}
    (hf : ∀ i, finiteAdeleIntegralMultiple N (f i)) :
    finiteAdeleIntegralMultiple N (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact add (hf 0) (hf 1)

end FiniteAdeleIntegralMultiple

/-- Matrix congruence to the identity modulo `N` in the integral finite
adeles. -/
def generalLinearTwoMatrixPrincipalCongruent (N : ℕ)
    (g : GeneralLinearTwoFiniteAdeleMatrixGroup) : Prop :=
  ∀ i j : Fin 2,
    finiteAdeleIntegralMultiple N
      ((g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j -
        if i = j then 1 else 0)

theorem generalLinearTwoMatrixPrincipalCongruent_one (N : ℕ) :
    generalLinearTwoMatrixPrincipalCongruent N
      (1 : GeneralLinearTwoFiniteAdeleMatrixGroup) := by
  intro i j
  change finiteAdeleIntegralMultiple N
    ((if i = j then (1 : RationalFiniteAdeleRing) else 0) -
      if i = j then 1 else 0)
  simpa using! FiniteAdeleIntegralMultiple.zero N

theorem generalLinearTwoMatrixPrincipalCongruent_mul
    {N : ℕ} {g h : GeneralLinearTwoFiniteAdeleMatrixGroup}
    (hh_int : generalLinearTwoMatrixIntegral h)
    (hg : generalLinearTwoMatrixPrincipalCongruent N g)
    (hh : generalLinearTwoMatrixPrincipalCongruent N h) :
    generalLinearTwoMatrixPrincipalCongruent N (g * h) := by
  intro i j
  have hsum : finiteAdeleIntegralMultiple N
      (∑ k : Fin 2,
        (((g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i k -
            if i = k then 1 else 0) *
          (h : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) k j)) := by
    apply FiniteAdeleIntegralMultiple.sum_fin_two
    intro k
    exact FiniteAdeleIntegralMultiple.mul_right (hg i k) (hh_int.1 k j)
  have htotal := FiniteAdeleIntegralMultiple.add hsum (hh i j)
  convert htotal using 1
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring

theorem generalLinearTwoMatrixPrincipalCongruent_inv
    {N : ℕ} {g : GeneralLinearTwoFiniteAdeleMatrixGroup}
    (hg_int : generalLinearTwoMatrixIntegral g)
    (hg : generalLinearTwoMatrixPrincipalCongruent N g) :
    generalLinearTwoMatrixPrincipalCongruent N g⁻¹ := by
  intro i j
  have hsum : finiteAdeleIntegralMultiple N
      (∑ k : Fin 2,
        (((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
            Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i k *
          ((g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) k j -
            if k = j then 1 else 0))) := by
    apply FiniteAdeleIntegralMultiple.sum_fin_two
    intro k
    exact FiniteAdeleIntegralMultiple.mul_left (hg_int.2 i k) (hg k j)
  apply FiniteAdeleIntegralMultiple.neg at hsum
  convert hsum using 1
  have hinv_mul :
      ((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
          Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
        (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) = 1 :=
    Units.inv_mul g
  have hentry := congrArg
    (fun u : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing => u i j) hinv_mul
  change
    ((((g⁻¹ : GeneralLinearTwoFiniteAdeleMatrixGroup) :
          Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) *
        (g : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing)) i j) =
      (1 : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) i j at hentry
  rw [Matrix.mul_apply] at hentry
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two] at hentry ⊢ <;> linear_combination hentry

/-- The matrix principal congruence subgroup at `N`. -/
def generalLinearTwoMatrixPrincipalLevel (N : ℕ) :
    Subgroup GeneralLinearTwoFiniteAdeleMatrixGroup where
  carrier := {g | generalLinearTwoMatrixIntegral g ∧
    generalLinearTwoMatrixPrincipalCongruent N g}
  one_mem' := ⟨generalLinearTwoMatrixIntegral_one,
    generalLinearTwoMatrixPrincipalCongruent_one N⟩
  mul_mem' := fun hg hh =>
    ⟨generalLinearTwoMatrixIntegral_mul hg.1 hh.1,
      generalLinearTwoMatrixPrincipalCongruent_mul hh.1 hg.2 hh.2⟩
  inv_mem' := fun hg =>
    ⟨generalLinearTwoMatrixIntegral_inv hg.1,
      generalLinearTwoMatrixPrincipalCongruent_inv hg.1 hg.2⟩

/-- The represented principal congruence subgroup of `GL₂(A_f)`. -/
noncomputable def generalLinearTwoFiniteAdelePrincipalLevel (N : ℕ) :
    Subgroup (GeneralLinearTwoFiniteAdeleGroup.Points RationalFiniteAdeleRing) :=
  Subgroup.comap
    (affineGroupPointsMulEquiv (Fin 2) ℚ).toMonoidHom
    (generalLinearTwoMatrixPrincipalLevel N)

theorem generalLinearTwoFiniteAdelePrincipalLevel_le_integral (N : ℕ) :
    generalLinearTwoFiniteAdelePrincipalLevel N ≤
      generalLinearTwoFiniteAdeleIntegralLevel := by
  intro g hg
  exact hg.1

/-- Principal-level indices at the fixed residue characteristic `p`.

The lower bound is the arithmetic range in which torsion-freeness is to be
proved.  Coprimality is part of the index itself: a level divisible by `p`
cannot be supplied to the prime-to-`p` modular production path. -/
def ModularPrincipalLevelIndex (p : ℕ) :=
  {N : ℕ // 3 ≤ N ∧ Nat.Coprime N p}

theorem ModularPrincipalLevelIndex.ne_zero {p : ℕ}
    (c : ModularPrincipalLevelIndex p) :
    c.1 ≠ 0 := by
  exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) c.2.1)

theorem three_coprime_of_prime_five_le
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have hp_le_three : p ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) h
  omega

/-- The fixed principal level `N = 3`, available at every production prime
`p ≥ 5`. -/
def ModularPrincipalLevelIndex.three
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ModularPrincipalLevelIndex p :=
  ⟨3, le_rfl, three_coprime_of_prime_five_le p hp hp5⟩

end VasiuICM
