import RequestProject.Bridge.TauCetiAnalyticCM
import RequestProject.Bridge.RationalInterpolation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc

/-!
# The `x`-coordinate of an analytic CM endomorphism has algebraic coefficients

Let `A ⊆ ℂ` be a subfield containing the values `℘(z)` at the torsion points `z ∉ Λ`. For a
multiplier `a` of `Λ`, the rational function `r` with `x ∘ [a] = r(x)` takes the torsion values
`℘(z)` to the torsion values `℘(a z)`, at infinitely many points `z = ω₁ / (n + 3)`. By rational
interpolation `r` is a quotient of polynomials over `A`.

This is step (i-b2) of CM-4e in the CM main theorem plan.
-/

set_option backward.isDefEq.respectTransparency true

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge.AnalyticCM

variable {L : PeriodPair}

/-- The points `ω₁ / (n + 3)`. -/
noncomputable def testPoint (L : PeriodPair) (n : ℕ) : ℂ := ((1 / ((n : ℚ) + 3) : ℚ) : ℂ) * L.ω₁

private theorem rat_den_ne_one_of_pos_of_lt_one {q : ℚ} (h0 : 0 < q) (h1 : q < 1) : q.den ≠ 1 := by
  intro hq
  have : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hq
  have h0' : 0 < q.num := Rat.num_pos.mpr h0
  have h1' : q.num < 1 := by
    have : (q.num : ℚ) < 1 := by rw [this]; exact h1
    exact_mod_cast this
  omega

private theorem mem_lattice_rat_mul_ω₁_iff (q : ℚ) :
    ((q : ℂ) * L.ω₁) ∈ L.lattice ↔ q.den = 1 := by
  have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0))
  simpa using this

theorem testPoint_notMem (n : ℕ) : testPoint L n ∉ L.lattice := by
  rw [testPoint, mem_lattice_rat_mul_ω₁_iff]
  have h3 : (3 : ℚ) ≤ (n : ℚ) + 3 := by linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
  apply rat_den_ne_one_of_pos_of_lt_one
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

theorem testPoint_torsion (n : ℕ) : ((n + 3 : ℕ) : ℂ) * testPoint L n ∈ L.lattice := by
  have : ((n + 3 : ℕ) : ℂ) * testPoint L n = L.ω₁ := by
    rw [testPoint, ← mul_assoc]
    have hne : ((n : ℚ) + 3) ≠ 0 := by positivity
    have : ((n + 3 : ℕ) : ℂ) * (((1 / ((n : ℚ) + 3) : ℚ)) : ℂ) = 1 := by
      push_cast
      have : ((n : ℂ) + 3) ≠ 0 := by exact_mod_cast hne
      field_simp
    rw [this, one_mul]
  rw [this]; exact L.ω₁_mem_lattice

theorem weierstrassP_testPoint_injective :
    Function.Injective fun n : ℕ ↦ L.weierstrassP (testPoint L n) := by
  intro n m hnm
  simp only at hnm
  rw [L.weierstrassP_eq_weierstrassP_iff (testPoint_notMem n) (testPoint_notMem m)] at hnm
  by_contra hne
  have hn3 : (0 : ℚ) < (n : ℚ) + 3 := by positivity
  have hm3 : (0 : ℚ) < (m : ℚ) + 3 := by positivity
  rcases hnm with h | h
  · rw [testPoint, testPoint, ← sub_mul, ← Rat.cast_sub, mem_lattice_rat_mul_ω₁_iff] at h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · apply rat_den_ne_one_of_pos_of_lt_one _ _ h
      · rw [sub_pos]; apply one_div_lt_one_div_of_lt hn3; exact_mod_cast (by omega : n + 3 < m + 3)
      · have : 1 / ((n : ℚ) + 3) ≤ 1 / 3 := by
          apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg n : (0:ℚ) ≤ n)]
        have : 0 < 1 / ((m : ℚ) + 3) := by positivity
        linarith
    · have h' := h
      rw [← Rat.den_neg_eq_den, neg_sub] at h'
      apply rat_den_ne_one_of_pos_of_lt_one _ _ h'
      · rw [sub_pos]; apply one_div_lt_one_div_of_lt hm3; exact_mod_cast (by omega : m + 3 < n + 3)
      · have : 1 / ((m : ℚ) + 3) ≤ 1 / 3 := by
          apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg m : (0:ℚ) ≤ m)]
        have : 0 < 1 / ((n : ℚ) + 3) := by positivity
        linarith
  · rw [testPoint, testPoint, ← add_mul, ← Rat.cast_add, mem_lattice_rat_mul_ω₁_iff] at h
    apply rat_den_ne_one_of_pos_of_lt_one _ _ h
    · positivity
    · have h1 : 1 / ((n : ℚ) + 3) ≤ 1 / 3 := by
        apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg n : (0:ℚ) ≤ n)]
      have h2 : 1 / ((m : ℚ) + 3) ≤ 1 / 3 := by
        apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg m : (0:ℚ) ≤ m)]
      linarith

open Classical in
/-- At a non-lattice point `z` where the denominator of `x ∘ [a]` does not vanish, `a z` is not a
lattice point and `℘(a z) = N(℘ z) / D(℘ z)`. -/
theorem weierstrassP_mul_eq_div (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L.lattice)
    {z : ℂ} (hz : z ∉ L.lattice)
    (hD : (scalarIsogeny a h).xRatFunc.denom.eval (L.weierstrassP z) ≠ 0) :
    (a : ℂ) * z ∉ L.lattice ∧ L.weierstrassP ((a : ℂ) * z) =
      (scalarIsogeny a h).xRatFunc.num.eval (L.weierstrassP z) /
        (scalarIsogeny a h).xRatFunc.denom.eval (L.weierstrassP z) := by
  have hP := pointMap_scalarIsogeny_weierstrassPoint a h z
  rw [L.weierstrassPoint_of_notMem hz] at hP
  have hne := (pointMap_ofIsogeny_some_eq_zero_iff (φ := scalarIsogeny a h)
    (L.nonsingular_weierstrassP hz)).not.mpr hD
  have haz : (a : ℂ) * z ∉ L.lattice := by
    intro hm
    rw [hP, L.weierstrassPoint_of_mem hm] at hne
    exact hne rfl
  refine ⟨haz, ?_⟩
  have hx := xCoord_pointMap_ofIsogeny_some (φ := scalarIsogeny a h)
    (L.nonsingular_weierstrassP hz) hD
  rw [hP, L.weierstrassPoint_of_notMem haz, Point.xCoord_some] at hx
  exact hx

/-- **The `x`-coordinate of an analytic CM endomorphism is defined over `A`**, for any subfield
`A ⊆ ℂ` containing the values of `℘` at torsion points off the lattice. -/
theorem exists_xRatFunc_model (A : IntermediateField ℚ ℂ)
    (hA : ∀ z : ℂ, z ∉ L.lattice → (∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * z ∈ L.lattice) →
      L.weierstrassP z ∈ A)
    (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L.lattice) :
    ∃ N' D' : A[X], D' ≠ 0 ∧
      N'.map (algebraMap A ℂ) * (scalarIsogeny a h).xRatFunc.denom =
        (scalarIsogeny a h).xRatFunc.num * D'.map (algebraMap A ℂ) := by
  classical
  set N := (scalarIsogeny a h).xRatFunc.num with hNdef
  set D := (scalarIsogeny a h).xRatFunc.denom with hDdef
  set d := max N.natDegree D.natDegree
  have hD0 : D ≠ 0 := RatFunc.denom_ne_zero _
  -- the good test points
  let G : Set ℕ := {n | D.eval (L.weierstrassP (testPoint L n)) ≠ 0}
  have hbad : {n : ℕ | D.eval (L.weierstrassP (testPoint L n)) = 0}.Finite := by
    have hfin : {x : ℂ | D.eval x = 0}.Finite := by
      have : {x : ℂ | D.eval x = 0} = (D.roots.toFinset : Set ℂ) := by
        ext x; simp [Polynomial.mem_roots hD0, hD0]
      rw [this]; exact Finset.finite_toSet _
    exact hfin.preimage (weierstrassP_testPoint_injective.injOn)
  have hG : G.Infinite := by
    have : G = {n : ℕ | D.eval (L.weierstrassP (testPoint L n)) = 0}ᶜ := by
      ext n; simp [G]
    rw [this]; exact hbad.infinite_compl
  obtain ⟨T, hTG, hTcard⟩ := hG.exists_subset_card_eq (2 * d + 1)
  have hmemA : ∀ n : ℕ, L.weierstrassP (testPoint L n) ∈ A := fun n ↦
    hA _ (testPoint_notMem n) ⟨n + 3, by omega, testPoint_torsion n⟩
  let pt : ℕ → A := fun n ↦ ⟨L.weierstrassP (testPoint L n), hmemA n⟩
  have hpt : Function.Injective pt := fun n m hnm ↦
    weierstrassP_testPoint_injective (congrArg Subtype.val hnm)
  let S : Finset A := T.map ⟨pt, hpt⟩
  have hS : S.card = 2 * d + 1 := by rw [Finset.card_map, hTcard]
  let b : A → A := fun x ↦
    if hx : N.eval (x : ℂ) / D.eval (x : ℂ) ∈ A then ⟨_, hx⟩ else 0
  have hb : ∀ x ∈ S, N.eval (algebraMap A ℂ x) = algebraMap A ℂ (b x) * D.eval (algebraMap A ℂ x) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hx
    have hDn : D.eval (L.weierstrassP (testPoint L n)) ≠ 0 := hTG hn
    obtain ⟨haz, heq⟩ := weierstrassP_mul_eq_div a h (testPoint_notMem n) hDn
    have hmem : N.eval (L.weierstrassP (testPoint L n)) / D.eval (L.weierstrassP (testPoint L n)) ∈ A := by
      rw [← heq]
      refine hA _ haz ⟨n + 3, by omega, ?_⟩
      rw [mul_left_comm]; exact h _ (testPoint_torsion n)
    change N.eval (pt n : ℂ) = (b (pt n) : ℂ) * D.eval (pt n : ℂ)
    simp only [b, pt, dif_pos hmem]
    field_simp
  obtain ⟨N', D', hD'0, -, -, hkey⟩ := RationalInterpolation.exists_map_mul_eq_mul_map
    (d := d) (N := N) (D := D) (le_max_left _ _) (le_max_right _ _) hD0 S hS b hb
  exact ⟨N', D', hD'0, hkey⟩

end VasiuICM.TauCetiBridge.AnalyticCM
