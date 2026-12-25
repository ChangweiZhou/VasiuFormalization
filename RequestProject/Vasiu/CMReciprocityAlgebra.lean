import RequestProject.Vasiu.CMStageLatticeValues

/-!
# Algebraic lemmas for reciprocity from the main theorem of complex multiplication
-/
noncomputable section
namespace VasiuICM.CanonicalShimuraModel
open ModularCurveShimura StandardModularFullLevelReduction

theorem exists_int_of_hodgeVec_mem_lattice (J : HodgeDomain) (q : RationalMatrixGL2)
    (y : Fin 2 → ℚ)
    (h : hodgeVec J ((q : Matrix (Fin 2) (Fin 2) ℚ).mulVec y) ∈ (hodgePair J q).lattice) :
    ∃ m n : ℤ, y 0 = m ∧ y 1 = n := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  refine ⟨m, n, ?_⟩
  rw [hodgeVec_mulVec] at hmn
  have hind := (hodgePair J q).indep
  rw [LinearIndependent.pair_iff] at hind
  have h0 := hind ((y 0 : ℝ) - m) ((y 1 : ℝ) - n) (by
    change ((y 0 : ℝ) - m) • (hodgePair J q).ω₁ + ((y 1 : ℝ) - n) • (hodgePair J q).ω₂ = 0
    simp only [Complex.real_smul]
    change _ * hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 0) +
      _ * hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 1) = 0
    push_cast
    change (m : ℂ) * (hodgePair J q).ω₁ + (n : ℂ) * (hodgePair J q).ω₂ = _ at hmn
    change (m : ℂ) * hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 0) +
      (n : ℂ) * hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 1) = _ at hmn
    linear_combination -hmn)
  constructor
  · have := h0.1; exact_mod_cast (sub_eq_zero.mp this)
  · have := h0.2; exact_mod_cast (sub_eq_zero.mp this)

/-- A column of an invertible matrix modulo `N ≥ 2`, divided by `N`, is not integral. -/
theorem residue_col_not_int {N : ℕ} (hN : 2 ≤ N) (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N))
    (j : Fin 2) :
    ¬ ∃ m n : ℤ, ((((C : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 j).val : ℚ) / N) = m ∧
      ((((C : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 j).val : ℚ) / N) = n := by
  rintro ⟨m, n, hm, hn⟩
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hzero : ∀ i : Fin 2, ∀ t : ℤ, ((((C : Matrix (Fin 2) (Fin 2) (ZMod N)) i j).val : ℚ) / N) = t →
      (C : Matrix (Fin 2) (Fin 2) (ZMod N)) i j = 0 := by
    intro i t ht
    have hq : ((((C : Matrix (Fin 2) (Fin 2) (ZMod N)) i j).val : ℚ)) = t * N := by
      rw [div_eq_iff hN0] at ht; exact ht
    have hv : (((C : Matrix (Fin 2) (Fin 2) (ZMod N)) i j).val : ℤ) = t * N := by exact_mod_cast hq
    have hlt := ZMod.val_lt ((C : Matrix (Fin 2) (Fin 2) (ZMod N)) i j)
    have h1 : 0 ≤ t * (N : ℤ) := hv ▸ Int.natCast_nonneg _
    have h2 : t * (N : ℤ) < N := by rw [← hv]; exact_mod_cast hlt
    have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hN
    have ht0 : t = 0 := by
      rcases lt_trichotomy t 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [ht0, zero_mul] at hv
    have : ((C : Matrix (Fin 2) (Fin 2) (ZMod N)) i j).val = 0 := by exact_mod_cast hv
    exact (ZMod.val_eq_zero _).mp this
  have h0 := hzero 0 m hm
  have h1 := hzero 1 n hn
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp C.isUnit
  have : (C : Matrix (Fin 2) (Fin 2) (ZMod N)).det = 0 := by
    fin_cases j <;> simp_all [Matrix.det_fin_two]
  rw [this] at hdet
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  exact not_isUnit_zero hdet

/-- `σ` carries Deuring coordinates of scaled data to Deuring coordinates. -/
theorem map_deuringX_of_scale (σ : ℂ →+* ℂ) {c : ℂ} (hc : c ≠ 0)
    {g a₀ b₀ a₁ b₁ a g' a₀' b₀' a₁' b₁' a' : ℂ}
    (hg : σ g = c ^ 4 * g') (h0 : σ a₀ = c ^ 2 * a₀') (h0' : σ b₀ = c ^ 3 * b₀')
    (h1 : σ a₁ = c ^ 2 * a₁') (h1' : σ b₁ = c ^ 3 * b₁') (h : σ a = c ^ 2 * a') :
    σ (deuringX g a₀ b₀ a₁ b₁ a) = deuringX g' a₀' b₀' a₁' b₁' a' := by
  rw [map_deuringX, hg, h0, h0', h1, h1', h, deuringX_scale c hc]

theorem map_deuringY_of_scale (σ : ℂ →+* ℂ) {c : ℂ} (hc : c ≠ 0)
    {g a₀ b₀ a₁ b₁ a b g' a₀' b₀' a₁' b₁' a' b' : ℂ}
    (hg : σ g = c ^ 4 * g') (h0 : σ a₀ = c ^ 2 * a₀') (h0' : σ b₀ = c ^ 3 * b₀')
    (h1 : σ a₁ = c ^ 2 * a₁') (h1' : σ b₁ = c ^ 3 * b₁') (h : σ a = c ^ 2 * a')
    (h' : σ b = c ^ 3 * b') :
    σ (deuringY g a₀ b₀ a₁ b₁ a b) = deuringY g' a₀' b₀' a₁' b₁' a' b' := by
  rw [map_deuringY, hg, h0, h0', h1, h1', h, h', deuringY_scale c hc]

end VasiuICM.CanonicalShimuraModel
