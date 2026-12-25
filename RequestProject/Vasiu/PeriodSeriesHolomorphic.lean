import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The Weierstrass invariants and division values are holomorphic in the period

For the lattice `ℤ + ℤ z` with `im z ≠ 0` and real numbers `α, β`, the quantities `g₂`, `g₃`,
`℘(α + β z)` and `℘'(α + β z)` are holomorphic functions of `z ∈ ℂ ∖ ℝ`, as long as `(α, β)` is not
integral. Both half planes are treated at once. The series are dominated, near a given `z`, by the
corresponding series for the Gaussian lattice.
-/
noncomputable section
open Complex Filter Topology
namespace VasiuICM.PeriodSeries

/-- The set of possible periods. -/
def nonreal : Set ℂ := {z | z.im ≠ 0}

theorem isOpen_nonreal : IsOpen nonreal := isOpen_ne_fun Complex.continuous_im continuous_const

/-- The period pair `(1, z)`. -/
def pair (z : ℂ) (hz : z.im ≠ 0) : PeriodPair where
  ω₁ := 1
  ω₂ := z
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have him := congrArg Complex.im h
    have ht : t = 0 := by
      have : t * z.im = 0 := by simpa using him
      exact (mul_eq_zero.mp this).resolve_right hz
    subst ht
    simpa using h

/-- The value at `z` of the real linear form with coordinates `(x, y)`. -/
def lin (z : ℂ) (x y : ℝ) : ℂ := x + y * z

theorem norm_lin_comparison (z₀ : ℂ) (h₀ : z₀.im ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 z₀, IsOpen U ∧ U ⊆ nonreal ∧ ∀ z ∈ U, ∀ x y : ℝ,
      ‖lin I x y‖ ≤ K * ‖lin z x y‖ ∧ ‖lin z x y‖ ≤ K * ‖lin I x y‖ := by
  let δ := |z₀.im| / 2
  have hδ : 0 < δ := by have := abs_pos.mpr h₀; positivity
  let R := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let U : Set ℂ := {z | δ < |z.im|} ∩ {z | ‖z‖ < R}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_im.abs)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hz₀ : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · change |z₀.im| / 2 < |z₀.im|
      have := abs_pos.mpr h₀; linarith
    · change ‖z₀‖ < ‖z₀‖ + 1; linarith
  refine ⟨1 + R + (1 + R) / δ, by positivity, U, hU.mem_nhds hz₀, hU, ?_, ?_⟩
  · intro z hz h
    have := hz.1
    change δ < |z.im| at this
    rw [h, abs_zero] at this
    linarith
  · intro z hz x y
    have h1 : δ < |z.im| := hz.1
    have h2 : ‖z‖ < R := hz.2
    have hI : ‖lin I x y‖ ≤ |x| + |y| := by
      refine (norm_add_le _ _).trans ?_
      simp
    have hIx : |x| ≤ ‖lin I x y‖ := by simpa [lin] using Complex.abs_re_le_norm (lin I x y)
    have hIy : |y| ≤ ‖lin I x y‖ := by simpa [lin] using Complex.abs_im_le_norm (lin I x y)
    have hy : δ * |y| ≤ ‖lin z x y‖ := by
      have := Complex.abs_im_le_norm (lin z x y)
      have he : (lin z x y).im = y * z.im := by simp [lin]
      rw [he, abs_mul] at this
      nlinarith [abs_nonneg y]
    have hy' : |y| ≤ ‖lin z x y‖ / δ := by rw [le_div_iff₀ hδ]; linarith
    have hx : |x| ≤ ‖lin z x y‖ + R * |y| := by
      have he : (x : ℂ) = lin z x y - y * z := by simp [lin]
      have : ‖(x : ℂ)‖ ≤ ‖lin z x y‖ + ‖(y : ℂ) * z‖ := by
        conv_lhs => rw [he]
        exact norm_sub_le _ _
      rw [norm_mul, Complex.norm_real, Complex.norm_real] at this
      simp only [Real.norm_eq_abs] at this
      nlinarith [abs_nonneg y]
    constructor
    · refine hI.trans ?_
      have h3 : R * |y| ≤ R * (‖lin z x y‖ / δ) := by gcongr
      have : (1 + R + (1 + R) / δ) * ‖lin z x y‖ =
        ‖lin z x y‖ + R * (‖lin z x y‖ / δ) + ‖lin z x y‖ / δ + R * ‖lin z x y‖ := by
        field_simp; ring
      rw [this]
      have : 0 ≤ R * ‖lin z x y‖ := by positivity
      linarith
    · have hz1 : ‖lin z x y‖ ≤ |x| + |y| * ‖z‖ := by
        refine (norm_add_le _ _).trans ?_
        simp
      have h4 : |y| * ‖z‖ ≤ ‖lin I x y‖ * R := by gcongr
      have : 0 ≤ (1 + R) / δ * ‖lin I x y‖ := by positivity
      nlinarith

/-- Summation over the lattice `ℤ + ℤ z` in coordinates. -/
theorem tsum_lattice (z : ℂ) (hz : z.im ≠ 0) (f : ℂ → ℂ) :
    ∑' l : (pair z hz).lattice, f l = ∑' q : ℤ × ℤ, f (lin z q.1 q.2) := by
  rw [← (pair z hz).latticeEquivProd.symm.toEquiv.tsum_eq]
  apply tsum_congr
  intro q
  congr 1
  refine ((pair z hz).latticeEquiv_symm_apply q).trans ?_
  simp [lin, pair]

theorem summable_lattice (z : ℂ) (hz : z.im ≠ 0) (f : ℂ → ℂ)
    (h : Summable fun l : (pair z hz).lattice => f l) :
    Summable fun q : ℤ × ℤ => f (lin z q.1 q.2) := by
  rw [← (pair z hz).latticeEquivProd.symm.toEquiv.summable_iff] at h
  refine h.congr fun q => ?_
  change f _ = f _
  congr 1
  refine ((pair z hz).latticeEquiv_symm_apply q).trans ?_
  simp [lin, pair]

theorem summable_gaussian_cube (α β : ℝ) :
    Summable fun q : ℤ × ℤ => ‖(lin I (q.1 - α) (q.2 - β)) ^ 3‖⁻¹ := by
  have hI : I.im ≠ 0 := by simp
  have h := (pair I hI).hasSum_sumInvPow (lin I α β) (r := 3) (by norm_num)
  have h2 := (summable_lattice I hI (fun l => ((l - lin I α β) ^ 3)⁻¹) h.summable).norm
  refine h2.congr fun q => ?_
  rw [norm_inv]
  congr 3
  simp [lin]; ring

theorem summable_gaussian_pow (n : ℕ) (hn : 2 < n) :
    Summable fun q : ℤ × ℤ => ‖(lin I q.1 q.2) ^ n‖⁻¹ := by
  have hI : I.im ≠ 0 := by simp
  have h := (pair I hI).hasSum_sumInvPow 0 (r := n) hn
  have h2 := (summable_lattice I hI (fun l => ((l - 0) ^ n)⁻¹) h.summable).norm
  refine h2.congr fun q => ?_
  rw [norm_inv, sub_zero]

theorem lin_ne_zero {z : ℂ} (hz : z.im ≠ 0) {x y : ℝ} (h : ¬ (x = 0 ∧ y = 0)) : lin z x y ≠ 0 := by
  intro h0
  apply h
  have him := congrArg Complex.im h0
  have hy : y = 0 := by
    have : y * z.im = 0 := by simpa [lin] using him
    exact (mul_eq_zero.mp this).resolve_right hz
  subst hy
  have := congrArg Complex.re h0
  exact ⟨by simpa [lin] using this, rfl⟩

theorem differentiable_lin (x y : ℝ) : Differentiable ℂ fun z => lin z x y := by
  unfold lin; fun_prop

/-- A series over `ℤ²` that is locally dominated is holomorphic. -/
theorem differentiableOn_tsum_of_local_bound (f : ℤ × ℤ → ℂ → ℂ)
    (hf : ∀ q, DifferentiableOn ℂ (f q) nonreal)
    (hb : ∀ z₀ ∈ nonreal, ∃ U, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ nonreal ∧ ∃ u : ℤ × ℤ → ℝ, Summable u ∧
      ∀ q, ∀ z ∈ U, ‖f q z‖ ≤ u q) :
    DifferentiableOn ℂ (fun z => ∑' q, f q z) nonreal := by
  intro z₀ hz₀
  obtain ⟨U, hU, hzU, hsub, u, hu, hbd⟩ := hb z₀ hz₀
  have h := differentiableOn_tsum_of_summable_norm hu (fun q => (hf q).mono hsub) hU
    (fun q z hz => hbd q z hz)
  exact (h.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

theorem pow_inv_bound {K : ℝ} {a b : ℂ} (n : ℕ) (hb : b ≠ 0) (h : ‖a‖ ≤ K * ‖b‖)
    (ha : a ≠ 0) : ‖b ^ n‖⁻¹ ≤ K ^ n * ‖a ^ n‖⁻¹ := by
  rw [norm_pow, norm_pow]
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have : ‖a‖ ^ n ≤ (K * ‖b‖) ^ n := by gcongr
  rw [mul_pow] at this
  calc (1 : ℝ) = ‖a‖ ^ n * (‖a‖ ^ n)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
    _ ≤ (K ^ n * ‖b‖ ^ n) * (‖a‖ ^ n)⁻¹ := by gcongr
    _ = _ := by ring

theorem eisenstein_holomorphic (n : ℕ) (hn : 2 < n) :
    DifferentiableOn ℂ (fun z => ∑' q : ℤ × ℤ, ((lin z q.1 q.2) ^ n)⁻¹) nonreal := by
  apply differentiableOn_tsum_of_local_bound
  · intro q z hz
    by_cases h : (q.1 : ℝ) = 0 ∧ (q.2 : ℝ) = 0
    · have : (fun z => ((lin z q.1 q.2) ^ n)⁻¹) = fun _ => 0 := by
        funext z
        rw [h.1, h.2]
        simp [lin, show n ≠ 0 by omega]
      rw [this]
      exact differentiableWithinAt_const _
    · exact (((differentiable_lin _ _).pow n).differentiableAt.inv
        (pow_ne_zero n (lin_ne_zero hz h))).differentiableWithinAt
  · intro z₀ hz₀
    obtain ⟨K, hK, U, hUn, hU, hsub, hc⟩ := norm_lin_comparison z₀ hz₀
    refine ⟨U, hU, mem_of_mem_nhds hUn, hsub, _, (summable_gaussian_pow n hn).mul_left (K ^ n), ?_⟩
    intro q z hz
    by_cases h : (q.1 : ℝ) = 0 ∧ (q.2 : ℝ) = 0
    · rw [h.1, h.2]
      simp [lin, show n ≠ 0 by omega]
    · rw [norm_inv]
      exact pow_inv_bound n (lin_ne_zero (hsub hz) h) (hc z hz _ _).1
        (lin_ne_zero (by simp) h)

variable {α β : ℝ}

theorem shift_ne_zero (h : ¬ ∃ m n : ℤ, (m : ℝ) = α ∧ (n : ℝ) = β) (q : ℤ × ℤ) :
    ¬ ((q.1 : ℝ) - α = 0 ∧ (q.2 : ℝ) - β = 0) :=
  fun hq => h ⟨q.1, q.2, by linarith [hq.1], by linarith [hq.2]⟩

theorem lin_sub (z : ℂ) (x y : ℝ) : lin z (x - α) (y - β) = lin z x y - lin z α β := by
  simp [lin]; ring

theorem derivative_series_holomorphic (h : ¬ ∃ m n : ℤ, (m : ℝ) = α ∧ (n : ℝ) = β) :
    DifferentiableOn ℂ
      (fun z => ∑' q : ℤ × ℤ, 2 / (lin z α β - lin z q.1 q.2) ^ 3) nonreal := by
  have he (z : ℂ) (q : ℤ × ℤ) : 2 / (lin z α β - lin z q.1 q.2) ^ 3 =
      -2 * ((lin z (q.1 - α) (q.2 - β)) ^ 3)⁻¹ := by
    rw [lin_sub, show lin z q.1 q.2 - lin z α β = -(lin z α β - lin z q.1 q.2) by ring,
      Odd.neg_pow (by decide), inv_neg, div_eq_mul_inv]
    ring
  simp only [he]
  apply differentiableOn_tsum_of_local_bound
  · intro q z hz
    exact ((((differentiable_lin _ _).pow 3).differentiableAt.inv
        (pow_ne_zero 3 (lin_ne_zero hz (shift_ne_zero h q)))).const_mul _).differentiableWithinAt
  · intro z₀ hz₀
    obtain ⟨K, hK, U, hUn, hU, hsub, hc⟩ := norm_lin_comparison z₀ hz₀
    refine ⟨U, hU, mem_of_mem_nhds hUn, hsub, _,
      ((summable_gaussian_cube α β).mul_left (K ^ 3)).mul_left 2, ?_⟩
    intro q z hz
    rw [norm_mul, norm_inv]
    have := pow_inv_bound 3 (lin_ne_zero (hsub hz) (shift_ne_zero h q)) (hc z hz _ _).1
        (lin_ne_zero (by simp) (shift_ne_zero h q))
    simp only [norm_neg, Complex.norm_ofNat]
    gcongr

theorem cube_young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y ^ 2 ≤ x ^ 3 + y ^ 3 := by
  rcases le_total x y with h | h
  · have : x * y ^ 2 ≤ y * y ^ 2 := by gcongr
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  · have : x * y ^ 2 ≤ x * x ^ 2 := by gcongr
    have : 0 ≤ y ^ 3 := by positivity
    nlinarith

theorem difference_bound (w l : ℂ) (hl : l ≠ 0) (hwl : l - w ≠ 0) :
    ‖1 / (w - l) ^ 2 - 1 / l ^ 2‖ ≤ 2 * ‖w‖ * (‖l ^ 3‖⁻¹ + ‖(l - w) ^ 3‖⁻¹) := by
  have he : 1 / (w - l) ^ 2 - 1 / l ^ 2 =
      w * (l⁻¹ * ((l - w)⁻¹) ^ 2 + (l - w)⁻¹ * (l⁻¹) ^ 2) := by
    have h1 : (w - l) ≠ 0 := by rw [← neg_ne_zero, neg_sub]; exact hwl
    field_simp
    ring
  rw [he, norm_mul]
  have h1 := cube_young (norm_nonneg l⁻¹) (norm_nonneg (l - w)⁻¹)
  have h2 := cube_young (norm_nonneg (l - w)⁻¹) (norm_nonneg l⁻¹)
  have h3 : ‖l⁻¹ * ((l - w)⁻¹) ^ 2 + (l - w)⁻¹ * (l⁻¹) ^ 2‖ ≤
      2 * (‖l ^ 3‖⁻¹ + ‖(l - w) ^ 3‖⁻¹) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have e1 : ‖l ^ 3‖⁻¹ = ‖l⁻¹‖ ^ 3 := by rw [norm_pow, norm_inv, inv_pow]
    have e2 : ‖(l - w) ^ 3‖⁻¹ = ‖(l - w)⁻¹‖ ^ 3 := by rw [norm_pow, norm_inv, inv_pow]
    rw [e1, e2]
    linarith
  calc _ ≤ ‖w‖ * (2 * (‖l ^ 3‖⁻¹ + ‖(l - w) ^ 3‖⁻¹)) := by gcongr
    _ = _ := by ring

theorem differentiableAt_weierstrass_term (a b : ℂ → ℂ) (z : ℂ) (ha : Differentiable ℂ a)
    (hb : Differentiable ℂ b) (h : a z - b z ≠ 0) (h0 : (∀ z, b z = 0) ∨ b z ≠ 0) :
    DifferentiableAt ℂ (fun z => 1 / (a z - b z) ^ 2 - 1 / (b z) ^ 2) z := by
  have d1 : DifferentiableAt ℂ (fun z => 1 / (a z - b z) ^ 2) z :=
    (differentiableAt_const _).fun_div (((ha z).fun_sub (hb z)).fun_pow 2) (pow_ne_zero 2 h)
  rcases h0 with h0 | h0
  · have e : (fun z => 1 / (a z - b z) ^ 2 - 1 / (b z) ^ 2) = fun z => 1 / (a z - b z) ^ 2 := by
      funext z; rw [h0 z]; simp
    rw [e]; exact d1
  · exact d1.fun_sub ((differentiableAt_const _).fun_div ((hb z).fun_pow 2) (pow_ne_zero 2 h0))

theorem weierstrass_series_holomorphic (h : ¬ ∃ m n : ℤ, (m : ℝ) = α ∧ (n : ℝ) = β) :
    DifferentiableOn ℂ (fun z => ∑' q : ℤ × ℤ,
      (1 / (lin z α β - lin z q.1 q.2) ^ 2 - 1 / (lin z q.1 q.2) ^ 2)) nonreal := by
  have hw (z : ℂ) (hz : z.im ≠ 0) (q : ℤ × ℤ) : lin z q.1 q.2 - lin z α β ≠ 0 := by
    rw [← lin_sub]; exact lin_ne_zero hz (shift_ne_zero h q)
  have hw' (z : ℂ) (hz : z.im ≠ 0) (q : ℤ × ℤ) : lin z α β - lin z q.1 q.2 ≠ 0 := by
    rw [← neg_ne_zero, neg_sub]; exact hw z hz q
  apply differentiableOn_tsum_of_local_bound
  · intro q z hz
    apply DifferentiableAt.differentiableWithinAt
    refine differentiableAt_weierstrass_term (fun z => lin z α β) (fun z => lin z q.1 q.2) z
      (differentiable_lin _ _) (differentiable_lin _ _) (hw' z hz q) ?_
    by_cases h0 : (q.1 : ℝ) = 0 ∧ (q.2 : ℝ) = 0
    · left
      intro z
      rw [h0.1, h0.2]
      simp [lin]
    · exact Or.inr (lin_ne_zero hz h0)
  · intro z₀ hz₀
    obtain ⟨K, hK, U, hUn, hU, hsub, hc⟩ := norm_lin_comparison z₀ hz₀
    let B : ℝ := K * ‖lin I α β‖
    have hB : 0 ≤ B := by positivity
    let u0 : ℤ × ℤ → ℝ := fun q => 2 * B * (K ^ 3 * ‖(lin I q.1 q.2) ^ 3‖⁻¹ +
      K ^ 3 * ‖(lin I (q.1 - α) (q.2 - β)) ^ 3‖⁻¹)
    have hu0 : Summable u0 := (((summable_gaussian_pow 3 (by norm_num)).mul_left _).add
      ((summable_gaussian_cube α β).mul_left _)).mul_left _
    let e0 : ℤ × ℤ → ℝ := fun q => if q = 0 then K ^ 2 * ‖(lin I (q.1 - α) (q.2 - β)) ^ 2‖⁻¹ else 0
    have he0 : Summable e0 := summable_of_ne_finset_zero (s := {0}) (by
      intro q hq; simp only [Finset.mem_singleton] at hq; simp [e0, hq])
    refine ⟨U, hU, mem_of_mem_nhds hUn, hsub, _, hu0.add he0, ?_⟩
    intro q z hz
    have hzn := hsub hz
    have h3 := pow_inv_bound 3 (lin_ne_zero hzn (shift_ne_zero h q)) (hc z hz _ _).1
        (lin_ne_zero (by simp) (shift_ne_zero h q))
    by_cases h0 : q = 0
    · subst h0
      have hz0 : lin z ((0 : ℤ × ℤ).1) ((0 : ℤ × ℤ).2) = 0 := by simp [lin]
      have h2 := pow_inv_bound 2 (lin_ne_zero hzn (shift_ne_zero h 0)) (hc z hz _ _).1
        (lin_ne_zero (by simp) (shift_ne_zero h 0))
      rw [lin_sub] at h2
      have : ‖1 / (lin z α β - lin z ((0 : ℤ × ℤ).1) ((0 : ℤ × ℤ).2)) ^ 2 -
          1 / (lin z ((0 : ℤ × ℤ).1) ((0 : ℤ × ℤ).2)) ^ 2‖ =
          ‖(lin z ((0 : ℤ × ℤ).1) ((0 : ℤ × ℤ).2) - lin z α β) ^ 2‖⁻¹ := by
        rw [hz0]; simp
      rw [this]
      have hpos : 0 ≤ u0 0 := by positivity
      have : e0 0 = K ^ 2 * ‖(lin I (((0 : ℤ × ℤ).1 : ℝ) - α) (((0 : ℤ × ℤ).2 : ℝ) - β)) ^ 2‖⁻¹ := by
        simp [e0]
      rw [this]
      linarith
    · have h0' : ¬ ((q.1 : ℝ) = 0 ∧ (q.2 : ℝ) = 0) := by
        rintro ⟨a, b⟩
        exact h0 (Prod.ext (by exact_mod_cast a) (by exact_mod_cast b))
      have h4 := pow_inv_bound 3 (lin_ne_zero hzn h0') (hc z hz _ _).1
        (lin_ne_zero (by simp) h0')
      refine (difference_bound _ _ (lin_ne_zero hzn h0') (hw z hzn q)).trans ?_
      rw [lin_sub] at h3
      have hB' : ‖lin z α β‖ ≤ B := (hc z hz _ _).2
      have he : e0 q = 0 := by simp [e0, h0]
      rw [he, add_zero]
      dsimp only [u0]
      gcongr

/-- `g₂` of `ℤ + ℤ z` as a holomorphic function. -/
def g₂ (z : ℂ) : ℂ := 60 * ∑' q : ℤ × ℤ, ((lin z q.1 q.2) ^ 4)⁻¹

/-- `g₃` of `ℤ + ℤ z` as a holomorphic function. -/
def g₃ (z : ℂ) : ℂ := 140 * ∑' q : ℤ × ℤ, ((lin z q.1 q.2) ^ 6)⁻¹

/-- `℘(α + β z)` for the lattice `ℤ + ℤ z`. -/
def wp (α β : ℝ) (z : ℂ) : ℂ :=
  ∑' q : ℤ × ℤ, (1 / (lin z α β - lin z q.1 q.2) ^ 2 - 1 / (lin z q.1 q.2) ^ 2)

/-- `℘'(α + β z)` for the lattice `ℤ + ℤ z`. -/
def wp' (α β : ℝ) (z : ℂ) : ℂ := -∑' q : ℤ × ℤ, 2 / (lin z α β - lin z q.1 q.2) ^ 3

theorem differentiableOn_g₂ : DifferentiableOn ℂ g₂ nonreal :=
  (eisenstein_holomorphic 4 (by norm_num)).const_mul 60

theorem differentiableOn_g₃ : DifferentiableOn ℂ g₃ nonreal :=
  (eisenstein_holomorphic 6 (by norm_num)).const_mul 140

theorem differentiableOn_wp (h : ¬ ∃ m n : ℤ, (m : ℝ) = α ∧ (n : ℝ) = β) :
    DifferentiableOn ℂ (wp α β) nonreal := weierstrass_series_holomorphic h

theorem differentiableOn_wp' (h : ¬ ∃ m n : ℤ, (m : ℝ) = α ∧ (n : ℝ) = β) :
    DifferentiableOn ℂ (wp' α β) nonreal := (derivative_series_holomorphic h).neg

theorem pair_g₂ (z : ℂ) (hz : z.im ≠ 0) : (pair z hz).g₂ = g₂ z :=
  congrArg (60 * ·) (tsum_lattice z hz fun l => (l ^ 4)⁻¹)

theorem pair_g₃ (z : ℂ) (hz : z.im ≠ 0) : (pair z hz).g₃ = g₃ z :=
  congrArg (140 * ·) (tsum_lattice z hz fun l => (l ^ 6)⁻¹)

theorem pair_weierstrassP (z : ℂ) (hz : z.im ≠ 0) :
    (pair z hz).weierstrassP (lin z α β) = wp α β z :=
  tsum_lattice z hz fun l => 1 / (lin z α β - l) ^ 2 - 1 / l ^ 2

theorem pair_derivWeierstrassP (z : ℂ) (hz : z.im ≠ 0) :
    (pair z hz).derivWeierstrassP (lin z α β) = wp' α β z :=
  congrArg Neg.neg (tsum_lattice z hz fun l => 2 / (lin z α β - l) ^ 3)

end VasiuICM.PeriodSeries
#print axioms VasiuICM.PeriodSeries.differentiableOn_g₂
#print axioms VasiuICM.PeriodSeries.differentiableOn_wp
#print axioms VasiuICM.PeriodSeries.differentiableOn_wp'
#print axioms VasiuICM.PeriodSeries.pair_weierstrassP
