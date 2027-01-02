import RequestProject.Vasiu.CMMainTheoremStatement
import RequestProject.Vasiu.ModularCMPoint
import RequestProject.Vasiu.CMLatticeScaling

/-!
# CM lattices are ideals (CM-1 of the plan for `CMMainTheorem`)

For a CM point `P`, the map `φ_J : ℚ² → ℂ` is `E`-linear: `φ_J(action(e) x) = ι(e) φ_J(x)`.
Hence, for any nonzero `v₀ ∈ ℚ²`, the lattice `φ_J(q ℤ²)` is `φ_J(v₀) · ι(𝔞)` for the
`ℤ`-lattice `𝔞 = {e ∈ E | action(e) v₀ ∈ q ℤ²}` of `E`.
-/

noncomputable section

namespace VasiuICM.CanonicalShimuraModel

open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction

/-- The second eigenvector equation `J₀₁ + J₁₁ z_J = i z_J`. -/
theorem period_second_eigen (J : HodgeDomain) :
    ((J.1 : HodgeMatrix) 0 1 : ℂ) + ((J.1 : HodgeMatrix) 1 1 : ℂ) * period J =
      Complex.I * period J := by
  have hsq := hodgeMatrix_sq J
  have hsq00R :
      (J.1 : HodgeMatrix) 0 0 * (J.1 : HodgeMatrix) 0 0 +
        (J.1 : HodgeMatrix) 0 1 * (J.1 : HodgeMatrix) 1 0 = -1 := by
    have h := congrArg (fun M : HodgeMatrix => M 0 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using! h
  have hsq10R :
      (J.1 : HodgeMatrix) 1 0 * (J.1 : HodgeMatrix) 0 0 +
        (J.1 : HodgeMatrix) 1 1 * (J.1 : HodgeMatrix) 1 0 = 0 := by
    have h := congrArg (fun M : HodgeMatrix => M 1 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using! h
  have hsq00 :
      ((J.1 : HodgeMatrix) 0 0 : ℂ) * ((J.1 : HodgeMatrix) 0 0 : ℂ) +
        ((J.1 : HodgeMatrix) 0 1 : ℂ) * ((J.1 : HodgeMatrix) 1 0 : ℂ) = -1 := by
    exact_mod_cast hsq00R
  have hsq10 :
      ((J.1 : HodgeMatrix) 1 0 : ℂ) * ((J.1 : HodgeMatrix) 0 0 : ℂ) +
        ((J.1 : HodgeMatrix) 1 1 : ℂ) * ((J.1 : HodgeMatrix) 1 0 : ℂ) = 0 := by
    exact_mod_cast hsq10R
  have hc : ((J.1 : HodgeMatrix) 1 0 : ℂ) ≠ 0 := by
    exact_mod_cast hodgeMatrix_lowerLeft_ne_zero J
  have htrace : ((J.1 : HodgeMatrix) 1 1 : ℂ) = -((J.1 : HodgeMatrix) 0 0 : ℂ) := by
    have htraceprod : ((J.1 : HodgeMatrix) 1 0 : ℂ) *
        (((J.1 : HodgeMatrix) 0 0 : ℂ) + ((J.1 : HodgeMatrix) 1 1 : ℂ)) = 0 := by
      linear_combination hsq10
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp htraceprod).resolve_left hc)
  rw [period]
  field_simp [hc]
  rw [htrace]
  ring_nf
  rw [Complex.I_sq]
  linear_combination hsq00

/-- **1a.** `φ_J(J x) = i φ_J(x)`. -/
theorem hodgeVecR_mulVec_J (J : HodgeDomain) (x : Fin 2 → ℝ) :
    hodgeVecR J ((J.1 : HodgeMatrix).mulVec x) = Complex.I * hodgeVecR J x := by
  have h1 := period_mul_lowerLeft_add_diag J
  have h2 := period_second_eigen J
  simp only [hodgeVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  push_cast
  linear_combination (x 0 : ℂ) * h1 + (x 1 : ℂ) * h2

/-- **1b.** `φ_J` is `E`-linear: `φ_J(action(e) x) = ι(e) φ_J(x)`. -/
theorem hodgeVec_action (P : ModularCMPoint) (e : P.E) (x : Fin 2 → ℚ) :
    hodgeVec P.J ((P.action e).mulVec x) = P.embedding e * hodgeVec P.J x := by
  have hc := P.compatible e
  have hx : (fun i => (((P.action e).mulVec x) i : ℝ)) =
      ((P.action e).map (algebraMap ℚ ℝ)).mulVec (fun i => (x i : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [hodgeVec, hx, hc, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hodgeVecR_add, hodgeVecR_smul, hodgeVecR_smul, hodgeVecR_mulVec_J,
    hodgeVec]
  conv_rhs => rw [← Complex.re_add_im (P.embedding e)]
  ring

/-- **1c.** For `v₀ ≠ 0`, `e ↦ action(e) v₀` is a `ℚ`-linear isomorphism `E ≃ ℚ²`. -/
def orbitMap (P : ModularCMPoint) (v₀ : Fin 2 → ℚ) : P.E →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun e := (P.action e).mulVec v₀
  map_add' a b := by rw [map_add, Matrix.add_mulVec]
  map_smul' c a := by
    rw [map_smul, Matrix.smul_mulVec, RingHom.id_apply]

theorem orbitMap_apply (P : ModularCMPoint) (v₀ : Fin 2 → ℚ) (e : P.E) :
    orbitMap P v₀ e = (P.action e).mulVec v₀ := rfl

theorem orbitMap_injective (P : ModularCMPoint) {v₀ : Fin 2 → ℚ} (hv : v₀ ≠ 0) :
    Function.Injective (orbitMap P v₀) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro e he
  by_contra hne
  apply hv
  have h1 : (P.action e⁻¹ * P.action e) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  calc v₀ = (P.action e⁻¹ * P.action e).mulVec v₀ := by rw [h1, Matrix.one_mulVec]
    _ = (P.action e⁻¹).mulVec (orbitMap P v₀ e) := by
        rw [orbitMap_apply, Matrix.mulVec_mulVec]
    _ = 0 := by rw [he, Matrix.mulVec_zero]

/-- The isomorphism `E ≃ₗ[ℚ] ℚ²`, `e ↦ action(e) v₀`. -/
def orbitEquiv (P : ModularCMPoint) {v₀ : Fin 2 → ℚ} (hv : v₀ ≠ 0) : P.E ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.ofBijective (orbitMap P v₀)
    ⟨orbitMap_injective P hv, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [P.finrank_eq, Module.finrank_fin_fun])).mp (orbitMap_injective P hv)⟩

theorem orbitEquiv_apply (P : ModularCMPoint) {v₀ : Fin 2 → ℚ} (hv : v₀ ≠ 0) (e : P.E) :
    orbitEquiv P hv e = (P.action e).mulVec v₀ := rfl

/-- Every rational vector is `φ_J(v₀)` times the image of an element of `E`. -/
theorem hodgeVec_eq_embedding_mul (P : ModularCMPoint) {v₀ : Fin 2 → ℚ} (hv : v₀ ≠ 0)
    (x : Fin 2 → ℚ) :
    hodgeVec P.J x = P.embedding ((orbitEquiv P hv).symm x) * hodgeVec P.J v₀ := by
  conv_lhs => rw [← (orbitEquiv P hv).apply_symm_apply x]
  rw [orbitEquiv_apply, hodgeVec_action]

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

/-- **1d.** Membership in the lattice `φ_J(q ℤ²)`: `φ_J(q y)` lies in it iff `y ∈ ℤ²`. -/
theorem mem_hodgePair_lattice_iff (J : HodgeDomain) (q : RationalMatrixGL2) (y : Fin 2 → ℚ) :
    hodgeVec J ((q : Matrix (Fin 2) (Fin 2) ℚ).mulVec y) ∈ (hodgePair J q).lattice ↔
      ∃ m n : ℤ, y 0 = m ∧ y 1 = n := by
  refine ⟨exists_int_of_hodgeVec_mem_lattice J q y, ?_⟩
  rintro ⟨m, n, hm, hn⟩
  refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
  rw [hodgeVec_mulVec, hm, hn]
  push_cast
  rfl

end VasiuICM.CanonicalShimuraModel
