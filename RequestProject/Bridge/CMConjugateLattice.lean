import PaperLib.NumberTheory.ClassFieldHecke.ComplexTorus
import RequestProject.Bridge.TauCetiAnalyticCMAlgebraic
import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Lattices of CM curves are commensurable (CM-4e (b), first part)

* An algebraic endomorphism `φ` of `E_Λ` is multiplication by a scalar `l` with `l Λ ⊆ Λ`
  (PaperLib's `exists_mul_weierstrassPoint_eq`), and `l` satisfies every polynomial relation
  `φ² − bφ + c = 0` of `φ`.
* If `α Λ ⊆ Λ` and `l Λ' ⊆ Λ'` for non-real `α, l` with `l ∈ ℚ + ℚ α`, then some `a ≠ 0` has
  `a Λ' ⊆ Λ`, i.e. there is a nonzero isogeny `E_Λ' → E_Λ`.
-/

set_option backward.isDefEq.respectTransparency true

open TauCeti TauCeti.Isogeny WeierstrassCurve

namespace VasiuICM.TauCetiBridge.CMConjugate

/-- **An algebraic endomorphism is a multiplier.** -/
theorem exists_multiplier (M : PeriodPair)
    (φ : Hom M.weierstrassCurve.toAffine M.weierstrassCurve.toAffine) :
    ∃ l : ℂ, (∀ z : ℂ, φ.pointMap (M.weierstrassPoint z) = M.weierstrassPoint (l * z)) ∧
      ∀ z ∈ M.lattice, l * z ∈ M.lattice := by
  obtain ⟨l, hl⟩ := TauCeti.ComplexTorus.exists_mul_weierstrassPoint_eq M φ
  refine ⟨l, hl, fun z hz ↦ ?_⟩
  have h0 : M.weierstrassPoint z = 0 := M.weierstrassPoint_eq_zero_iff.2 hz
  have := hl z
  rw [h0, Hom.pointMap_zero] at this
  exact M.weierstrassPoint_eq_zero_iff.1 this.symm

/-- The multiplier of an endomorphism satisfies its quadratic relation. -/
theorem multiplier_quadratic (M : PeriodPair)
    {φ : Hom M.weierstrassCurve.toAffine M.weierstrassCurve.toAffine} {b c : ℤ}
    (hφ : φ ^ 2 - b • φ + c • 1 = 0) {l : ℂ}
    (hl : ∀ z : ℂ, φ.pointMap (M.weierstrassPoint z) = M.weierstrassPoint (l * z)) :
    l ^ 2 - b * l + c = 0 := by
  have key : ∀ z : ℂ, (l ^ 2 - b * l + c) * z ∈ M.lattice := by
    intro z
    have h := congrArg (fun f : Hom _ _ ↦ f.pointMap (M.weierstrassPoint z)) hφ
    simp only [Hom.add_pointMap, Hom.sub_pointMap, Hom.zsmul_pointMap, Hom.pow_pointMap,
      Hom.one_def, Hom.id_pointMap, Hom.zero_pointMap] at h
    rw [show (φ.pointMap^[2]) (M.weierstrassPoint z) = M.weierstrassPoint (l * (l * z)) by
      simp [Function.iterate_succ, hl]] at h
    rw [hl, ← M.weierstrassPointHom_apply, ← M.weierstrassPointHom_apply,
      ← M.weierstrassPointHom_apply, ← map_zsmul, ← map_zsmul, ← map_sub, ← map_add,
      M.weierstrassPointHom_apply, M.weierstrassPoint_eq_zero_iff] at h
    convert h using 1
    simp only [zsmul_eq_mul]; ring
  by_contra hk
  have h1 := key (VasiuICM.TauCetiBridge.AnalyticCM.testPoint M 0 / (l ^ 2 - b * l + c))
  rw [mul_div_cancel₀ _ hk] at h1
  exact VasiuICM.TauCetiBridge.AnalyticCM.testPoint_notMem (L := M) 0 h1

/-- A non-real multiplier puts the second period in `ℚ(α) ω₁`. -/
theorem exists_ratio (L : PeriodPair) {α : ℂ} (hα : α.im ≠ 0)
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice) :
    ∃ m n : ℤ, n ≠ 0 ∧ L.ω₂ = (α - m) / n * L.ω₁ := by
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.1 (hαL _ L.ω₁_mem_lattice)
  have hω₁ : L.ω₁ ≠ 0 := L.ω₁_ne_zero
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    have : α = m := mul_right_cancel₀ hω₁ h.symm
    apply hα; rw [this]; simp
  refine ⟨m, n, hn, ?_⟩
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  field_simp
  linear_combination h

/-- **Two CM lattices with the same CM field are commensurable**: there is a nonzero `a` with
`a Λ' ⊆ Λ`. -/
theorem exists_mul_subset (L M : PeriodPair) {α l : ℂ} (hα : α.im ≠ 0)
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice) (hl : l.im ≠ 0)
    (hlM : ∀ z ∈ M.lattice, l * z ∈ M.lattice) (r s : ℚ) (hrs : l = r + s * α) :
    ∃ a : ℂˣ, ∀ z ∈ M.lattice, (a : ℂ) * z ∈ L.lattice := by
  obtain ⟨m, n, hn, hL2⟩ := exists_ratio L hα hαL
  obtain ⟨m', n', hn', hM2⟩ := exists_ratio M hl hlM
  set u : ℚ := (r - m' + s * m) / n'
  set v : ℚ := s * n / n'
  have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hn0' : (n' : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn'
  -- `β' = u + v β`
  have hβ : (l - m') / n' = (u : ℂ) + v * ((α - m) / n) := by
    simp only [u, v]; push_cast; rw [hrs]; field_simp; ring
  set D : ℕ := u.den * v.den
  have hD : (D : ℂ) ≠ 0 := by simp [D]
  have hDu : (D : ℂ) * u = ((u.num * v.den : ℤ) : ℂ) := by
    have h := Rat.mul_den_eq_num u
    have h' : (u : ℂ) * u.den = u.num := by exact_mod_cast h
    simp only [D]; push_cast; linear_combination (v.den : ℂ) * h'
  have hDv : (D : ℂ) * v = ((v.num * u.den : ℤ) : ℂ) := by
    have h := Rat.mul_den_eq_num v
    have h' : (v : ℂ) * v.den = v.num := by exact_mod_cast h
    simp only [D]; push_cast; linear_combination (u.den : ℂ) * h'
  have hω : M.ω₁ ≠ 0 := M.ω₁_ne_zero
  refine ⟨Units.mk0 ((D : ℂ) * L.ω₁ / M.ω₁) (div_ne_zero (mul_ne_zero hD L.ω₁_ne_zero) hω),
    fun z hz ↦ ?_⟩
  obtain ⟨x, y, rfl⟩ := PeriodPair.mem_lattice.1 hz
  refine PeriodPair.mem_lattice.2 ⟨D * x + y * (u.num * v.den), y * (v.num * u.den), ?_⟩
  rw [Units.val_mk0, hM2, hL2]
  have e1 : (D : ℂ) * L.ω₁ / M.ω₁ * (x * M.ω₁ + y * ((l - m') / n' * M.ω₁)) =
      (D : ℂ) * L.ω₁ * (x + y * ((l - m') / n')) := by field_simp
  rw [e1, hβ]
  push_cast at hDu hDv ⊢
  linear_combination (-(y : ℂ) * L.ω₁) * hDu - (y : ℂ) * ((α - m) / n * L.ω₁) * hDv

/-- **The conjugate of a lattice curve is a lattice curve**: for a ring endomorphism `σ` of `ℂ`
there is a period pair `M` with `σ E_Λ = E_M`. -/
theorem exists_map_eq (L : PeriodPair) (σ : ℂ →+* ℂ) :
    ∃ M : PeriodPair, L.weierstrassCurve.map σ = M.weierstrassCurve := by
  have hΔ0 : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
    rw [← PeriodPair.weierstrassCurve_Δ]
    exact L.weierstrassCurve_Δ_ne_zero
  have hΔ : (σ L.g₂) ^ 3 - 27 * (σ L.g₃) ^ 2 ≠ 0 := by
    have h : σ (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ≠ 0 := (map_ne_zero σ).mpr hΔ0
    simpa [map_sub, map_mul, map_pow, map_ofNat] using h
  obtain ⟨M, hM2, hM3⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  refine ⟨M, ?_⟩
  ext <;> simp [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
    PeriodPair.weierstrassCurve_a₃, hM2, hM3, map_div₀, map_ofNat]

theorem multiplier_of_eq (M : PeriodPair) {W : WeierstrassCurve ℂ} [W.IsElliptic]
    (hW : W = M.weierstrassCurve) (φ : Hom W.toAffine W.toAffine) {b c : ℤ}
    (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ l : ℂ, (∀ z ∈ M.lattice, l * z ∈ M.lattice) ∧ l ^ 2 - b * l + c = 0 := by
  subst hW
  obtain ⟨l, hl, hlM⟩ := exists_multiplier M φ
  exact ⟨l, hlM, multiplier_quadratic M hφ hl⟩

theorem im_ne_zero_of_quadratic {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) {α : ℂ}
    (hα : α ^ 2 - b * α + c = 0) : α.im ≠ 0 := by
  intro him
  have hre := congrArg Complex.re hα
  simp [sq, him] at hre
  have hd : ((b : ℝ) ^ 2 - 4 * c) < 0 := by exact_mod_cast hdisc
  nlinarith [sq_nonneg (2 * α.re - b)]

/-- **CM-4e (b), existence.** If `α` is a non-real multiplier of `Λ` and `σ E_Λ = E_M`, then
there is a nonzero `a` with `a Λ_M ⊆ Λ`: a nonzero isogeny `σ E_Λ → E_Λ`. -/
theorem exists_mul_subset_of_map_eq (L : PeriodPair) {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0)
    (α : L.lattice.leftOrder) (hα : (α : ℂ) ^ 2 - b * α + c = 0) (σ : ℂ →+* ℂ)
    (M : PeriodPair) (hM : L.weierstrassCurve.map σ = M.weierstrassCurve) :
    ∃ a : ℂˣ, ∀ z ∈ M.lattice, (a : ℂ) * z ∈ L.lattice := by
  have hαL : ∀ z ∈ L.lattice, (α : ℂ) * z ∈ L.lattice := fun z hz ↦
    Submodule.mem_leftOrder_iff.mp α.property z hz
  have hα0 : (α : ℂ).im ≠ 0 := im_ne_zero_of_quadratic hdisc hα
  set φ := VasiuICM.TauCetiBridge.AnalyticCM.analyticEndRingHom L α
  have hα' : α ^ 2 - b • α + c • (1 : L.lattice.leftOrder) = 0 := by
    apply Subtype.ext; simpa [zsmul_eq_mul] using hα
  have hφ : φ ^ 2 - b • φ + c • 1 = 0 := by
    have := congrArg (VasiuICM.TauCetiBridge.AnalyticCM.analyticEndRingHom L) hα'
    rwa [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero] at this
  have hφσ := TauCeti.VeluPointMap.map_quadratic_relation hφ σ
  obtain ⟨l, hlM, hl⟩ := multiplier_of_eq M (W := L.weierstrassCurve.map σ) hM (φ.map σ) hφσ
  have hfac : (l - α) * (l - (b - α)) = 0 := by linear_combination hl - hα
  rcases mul_eq_zero.1 hfac with h | h
  · have hl' : l = (0 : ℚ) + (1 : ℚ) * (α : ℂ) := by push_cast; linear_combination h
    exact exists_mul_subset L M hα0 hαL (by rw [hl']; simpa using hα0) hlM 0 1 hl'
  · have hl' : l = ((b : ℚ) : ℂ) + ((-1 : ℚ) : ℂ) * (α : ℂ) := by push_cast; linear_combination h
    exact exists_mul_subset L M hα0 hαL (by rw [hl']; simpa using hα0) hlM b (-1) hl'

end VasiuICM.TauCetiBridge.CMConjugate
