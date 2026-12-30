import RequestProject.Bridge.TauCetiAnalyticCMDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.LeadingTerm

/-!
# Descent of analytic isogenies between two lattice curves

The two-curve versions of `TauCetiIsogenyY`, `TauCetiAnalyticCMAlgebraic` and
`TauCetiAnalyticCMDescent`: for period pairs `L, L'` and `a ∈ ℂˣ` with `a Λ ⊆ Λ'`, the scalar
isogeny `ℂ/Λ → ℂ/Λ'` descends uniquely to `latticeCurveOver L A → latticeCurveOver L' A` for any
subfield `A ⊆ ℂ` containing `g₂, g₃` of both and every complex number integral over `A`. The
differential constant lies in `A` because its square is the inverse of the leading coefficient
of `x ∘ φ`, which is defined over `A`.

This prepares step (b) of CM-4e (the isogeny `μ : σE → E`).
-/

set_option backward.isDefEq.respectTransparency true

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge

section IsogenyY

variable {F : Type*} [Field F] [CharZero F] {W W' : WeierstrassCurve.Affine F}
  [W.IsElliptic] [W'.IsElliptic]

/-- **The `y`-coordinate of an isogeny between two curves with `a₁ = a₃ = 0`.** -/
theorem fieldPullback_genericY_eq₂ (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (ha₁' : W'.a₁ = 0)
    (ha₃' : W'.a₃ = 0) (φ : Isogeny W W') {N D : F[X]} (hD : D ≠ 0)
    (hu : φ.fieldPullback (genericX W') = aeval (genericX W) N / aeval (genericX W) D)
    {c : F} (hc0 : c ≠ 0)
    (hc : φ.pullbackDifferential (invariantDifferential W') = c • invariantDifferential W) :
    φ.fieldPullback (genericY W') =
      aeval (genericX W) (derivative N * D - N * derivative D) / aeval (genericX W) D ^ 2 *
        genericY W / algebraMap F W.FunctionField c := by
  set x := genericX W
  set y := genericY W
  set v := φ.fieldPullback (genericY W')
  have hDx := aeval_genericX_ne_zero (W := W) hD
  have hy0 : y ≠ 0 := genericY_ne_zero W
  have hv0 : v ≠ 0 := (_root_.map_ne_zero φ.fieldPullback).2 (genericY_ne_zero W')
  have hden : invariantDifferentialDenom W = 2 * y := by
    rw [invariantDifferentialDenom_def, ha₁, ha₃, map_zero, zero_mul, add_zero, add_zero]
  have hden'0 : invariantDifferentialDenom W' = 2 * genericY W' := by
    rw [invariantDifferentialDenom_def, ha₁', ha₃', map_zero, zero_mul, add_zero, add_zero]
  have hden' : φ.fieldPullback (invariantDifferentialDenom W') = 2 * v := by
    rw [hden'0, map_mul, map_ofNat]
  set dx := KaehlerDifferential.D F W.FunctionField x
  have hdx0 : dx ≠ 0 := by
    intro h0
    apply invariantDifferential_ne_zero W
    rw [invariantDifferential_def]
    change _ • dx = 0
    rw [h0, smul_zero]
  have hdu : KaehlerDifferential.D F W.FunctionField (aeval x N / aeval x D) =
      (aeval x (derivative N * D - N * derivative D) / aeval x D ^ 2) • dx := by
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, smul_smul, smul_smul,
      ← sub_smul, smul_smul]
    congr 1
    rw [map_sub, map_mul, map_mul]
    field_simp
  have hω := hc
  rw [invariantDifferential_def, pullbackDifferential_smul, pullbackDifferential_D, hu, hdu,
    map_inv₀, hden', invariantDifferential_def, hden, smul_smul] at hω
  change ((2 * v)⁻¹ * _) • dx = (c • ((2 * y)⁻¹ • dx)) at hω
  rw [← algebraMap_smul W.FunctionField c ((2 * y)⁻¹ • dx), smul_smul] at hω
  have hcoef := smul_left_injective W.FunctionField hdx0 hω
  have hc' : algebraMap F W.FunctionField c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hD2 : aeval x D ^ 2 ≠ 0 := pow_ne_zero _ hDx
  have h2 : aeval x (derivative N * D - N * derivative D) * y =
      v * algebraMap F W.FunctionField c * aeval x D ^ 2 := by
    have h2ne : (2 : W.FunctionField) ≠ 0 := by
      have h := (_root_.map_ne_zero (algebraMap F W.FunctionField)).2 (two_ne_zero (α := F))
      rwa [map_ofNat] at h
    have h' := hcoef
    field_simp at h'
    rw [div_eq_iff hD2] at h'
    linear_combination h'
  rw [eq_div_iff hc', div_mul_eq_mul_div, eq_div_iff hD2]
  linear_combination -h2

end IsogenyY

namespace AnalyticCM

variable {L L' : PeriodPair}

open Classical in
/-- Two-lattice version of `weierstrassP_mul_eq_div`. -/
theorem weierstrassP_mul_eq_div₂ (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice)
    {z : ℂ} (hz : z ∉ L.lattice)
    (hD : (scalarIsogeny a h).xRatFunc.denom.eval (L.weierstrassP z) ≠ 0) :
    (a : ℂ) * z ∉ L'.lattice ∧ L'.weierstrassP ((a : ℂ) * z) =
      (scalarIsogeny a h).xRatFunc.num.eval (L.weierstrassP z) /
        (scalarIsogeny a h).xRatFunc.denom.eval (L.weierstrassP z) := by
  have hP := pointMap_scalarIsogeny_weierstrassPoint a h z
  rw [L.weierstrassPoint_of_notMem hz] at hP
  have hne := (pointMap_ofIsogeny_some_eq_zero_iff (φ := scalarIsogeny a h)
    (L.nonsingular_weierstrassP hz)).not.mpr hD
  have haz : (a : ℂ) * z ∉ L'.lattice := by
    intro hm
    rw [hP, L'.weierstrassPoint_of_mem hm] at hne
    exact hne rfl
  refine ⟨haz, ?_⟩
  have hx := xCoord_pointMap_ofIsogeny_some (φ := scalarIsogeny a h)
    (L.nonsingular_weierstrassP hz) hD
  rw [hP, L'.weierstrassPoint_of_notMem haz, Point.xCoord_some] at hx
  exact hx

/-- Two-lattice version of `exists_xRatFunc_model`. -/
theorem exists_xRatFunc_model₂ (A : IntermediateField ℚ ℂ)
    (hA : ∀ z : ℂ, z ∉ L.lattice → (∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * z ∈ L.lattice) →
      L.weierstrassP z ∈ A)
    (hA' : ∀ z : ℂ, z ∉ L'.lattice → (∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * z ∈ L'.lattice) →
      L'.weierstrassP z ∈ A)
    (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    ∃ N' D' : A[X], D' ≠ 0 ∧
      N'.map (algebraMap A ℂ) * (scalarIsogeny a h).xRatFunc.denom =
        (scalarIsogeny a h).xRatFunc.num * D'.map (algebraMap A ℂ) := by
  classical
  set N := (scalarIsogeny a h).xRatFunc.num with hNdef
  set D := (scalarIsogeny a h).xRatFunc.denom with hDdef
  set d := max N.natDegree D.natDegree
  have hD0 : D ≠ 0 := RatFunc.denom_ne_zero _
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
  have hb : ∀ x ∈ S, N.eval (algebraMap A ℂ x) =
      algebraMap A ℂ (b x) * D.eval (algebraMap A ℂ x) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hx
    have hDn : D.eval (L.weierstrassP (testPoint L n)) ≠ 0 := hTG hn
    obtain ⟨haz, heq⟩ := weierstrassP_mul_eq_div₂ a h (testPoint_notMem n) hDn
    have hmem : N.eval (L.weierstrassP (testPoint L n)) /
        D.eval (L.weierstrassP (testPoint L n)) ∈ A := by
      rw [← heq]
      refine hA' _ haz ⟨n + 3, by omega, ?_⟩
      rw [mul_left_comm]; exact h _ (testPoint_torsion n)
    change N.eval (pt n : ℂ) = (b (pt n) : ℂ) * D.eval (pt n : ℂ)
    simp only [b, pt, dif_pos hmem]
    field_simp
  obtain ⟨N', D', hD'0, -, -, hkey⟩ := RationalInterpolation.exists_map_mul_eq_mul_map
    (d := d) (N := N) (D := D) (le_max_left _ _) (le_max_right _ _) hD0 S hS b hb
  exact ⟨N', D', hD'0, hkey⟩

/-- **The differential constant of a scalar isogeny lies in `A`**, when `x ∘ φ` is defined over
`A` and `A` contains every complex number integral over it: its square is the inverse of the
leading coefficient of `x ∘ φ`. -/
theorem pullbackConst_mem (A : IntermediateField ℚ ℂ) (hAc : ∀ z : ℂ, IsIntegral A z → z ∈ A)
    (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) (N' D' : A[X]) (hD'0 : D' ≠ 0)
    (hND : N'.map (algebraMap A ℂ) * (scalarIsogeny a h).xRatFunc.denom =
      (scalarIsogeny a h).xRatFunc.num * D'.map (algebraMap A ℂ))
    {c : ℂ} (hc : (scalarIsogeny a h).pullbackDifferential
      (invariantDifferential L'.weierstrassCurve.toAffine) =
        c • invariantDifferential L.weierstrassCurve.toAffine) : c ∈ A := by
  have hc0 : c ≠ 0 := Isogeny.ne_zero_of_pullbackDifferential_eq_smul _ hc
  have hlc := Isogeny.leadingCoeff_num_xRatFunc_mul_sq hc hc0 (two_ne_zero (α := ℂ))
  set N := (scalarIsogeny a h).xRatFunc.num
  have hmon : (scalarIsogeny a h).xRatFunc.denom.leadingCoeff = 1 :=
    (RatFunc.monic_denom _).leadingCoeff
  have hinj := (algebraMap A ℂ).injective
  have hkey := congrArg Polynomial.leadingCoeff hND
  rw [leadingCoeff_mul, leadingCoeff_mul, hmon, mul_one, leadingCoeff_map_of_injective hinj,
    leadingCoeff_map_of_injective hinj] at hkey
  have hD'lc : algebraMap A ℂ D'.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (leadingCoeff_ne_zero.2 hD'0)
  have hN : N.leadingCoeff = algebraMap A ℂ N'.leadingCoeff / algebraMap A ℂ D'.leadingCoeff := by
    rw [hkey, mul_div_cancel_right₀ _ hD'lc]
  have hNA : N.leadingCoeff ∈ A := by
    rw [hN]
    exact A.div_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
  have hN0 : N.leadingCoeff ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hlc; exact zero_ne_one hlc
  have hc2 : c ^ 2 ∈ A := by
    have : c ^ 2 = (N.leadingCoeff)⁻¹ := eq_inv_of_mul_eq_one_right hlc
    rw [this]; exact A.inv_mem hNA
  apply hAc
  refine ⟨X ^ 2 - C ⟨c ^ 2, hc2⟩, (monic_X_pow 2).sub_of_left
    (degree_C_le.trans_lt (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.2 (by norm_num))), ?_⟩
  simp [eval₂_sub, eval₂_X_pow, eval₂_C]

/-- **Descent of a scalar isogeny `ℂ/Λ → ℂ/Λ'` to `A`.** -/
theorem existsUnique_descent_scalarIsogeny₂ (A : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ A)
    (h3 : L.g₃ ∈ A) (h2' : L'.g₂ ∈ A) (h3' : L'.g₃ ∈ A)
    (hAc : ∀ z : ℂ, IsIntegral A z → z ∈ A)
    (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    ∃! ψ : Isogeny (latticeCurveOver L A h2 h3).toAffine (latticeCurveOver L' A h2' h3').toAffine,
      ψ.map (algebraMap A ℂ) = scalarIsogeny a h := by
  classical
  have hA : ∀ (M : PeriodPair) (hM2 : M.g₂ ∈ A) (hM3 : M.g₃ ∈ A) (z : ℂ), z ∉ M.lattice →
      (∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * z ∈ M.lattice) → M.weierstrassP z ∈ A := by
    rintro M hM2 hM3 z hz ⟨N, hN, hNz⟩
    exact hAc _ (isIntegral_weierstrassP_of_torsion M A hM2 hM3 hN hNz hz).1
  obtain ⟨N', D', hD'0, hND⟩ :=
    exists_xRatFunc_model₂ A (hA L h2 h3) (hA L' h2' h3') a h
  obtain ⟨c, hc, -⟩ := (scalarIsogeny a h).existsUnique_pullbackDifferential_invariantDifferential_eq_smul
  have hcA : c ∈ A := pullbackConst_mem A hAc a h N' D' hD'0 hND hc
  have hc0 : c ≠ 0 := Isogeny.ne_zero_of_pullbackDifferential_eq_smul _ hc
  have hD'ℂ : D'.map (algebraMap A ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap A ℂ).injective).mpr hD'0
  have hu : (scalarIsogeny a h).fieldPullback (genericX L'.weierstrassCurve.toAffine) =
      aeval (genericX L.weierstrassCurve.toAffine) (N'.map (algebraMap A ℂ)) /
        aeval (genericX L.weierstrassCurve.toAffine) (D'.map (algebraMap A ℂ)) := by
    rw [fieldPullback_genericX_eq_aeval_div, div_eq_div_iff
      (aeval_genericX_ne_zero (RatFunc.denom_ne_zero _)) (aeval_genericX_ne_zero hD'ℂ),
      ← map_mul, ← map_mul, hND, mul_comm]
  have hv := fieldPullback_genericY_eq₂ (W := L.weierstrassCurve.toAffine)
    (W' := L'.weierstrassCurve.toAffine) (by simp) (by simp) (by simp) (by simp)
    (scalarIsogeny a h) hD'ℂ hu hc0 hc
  set W₀ := latticeCurveOver L A h2 h3
  set W₁ := latticeCurveOver L' A h2' h3'
  have hfg := FunctionField.map_comp_algebraMap W₀.toAffine (algebraMap A ℂ)
  let mp : W₀.toAffine.FunctionField →+* L.weierstrassCurve.toAffine.FunctionField :=
    FunctionField.map W₀.toAffine (algebraMap A ℂ)
  let mp₁ : W₁.toAffine.FunctionField →+* L'.weierstrassCurve.toAffine.FunctionField :=
    FunctionField.map W₁.toAffine (algebraMap A ℂ)
  let g : W₁.toAffine.FunctionField →+* L.weierstrassCurve.toAffine.FunctionField :=
    (scalarIsogeny a h).fieldPullback.toRingHom.comp mp₁
  have hmapx : mp (genericX W₀.toAffine) = genericX L.weierstrassCurve.toAffine :=
    FunctionField.map_genericX _ _
  have hmapy : mp (genericY W₀.toAffine) = genericY L.weierstrassCurve.toAffine :=
    FunctionField.map_genericY _ _
  have hmapx₁ : mp₁ (genericX W₁.toAffine) = genericX L'.weierstrassCurve.toAffine :=
    FunctionField.map_genericX _ _
  have hmapy₁ : mp₁ (genericY W₁.toAffine) = genericY L'.weierstrassCurve.toAffine :=
    FunctionField.map_genericY _ _
  let S : Subfield W₁.toAffine.FunctionField := (mp.fieldRange).comap g
  have hmp : ∀ p : A[X], mp (aeval (genericX W₀.toAffine) p) =
      aeval (genericX L.weierstrassCurve.toAffine) (p.map (algebraMap A ℂ)) := fun p ↦ by
    rw [← hmapx]; exact map_aeval_eq _ _ hfg _ p
  have hmpc : mp (algebraMap A W₀.toAffine.FunctionField ⟨c, hcA⟩) =
      algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField c :=
    FunctionField.map_algebraMap _ _ _
  have hconst : ∀ r : A, algebraMap A W₁.toAffine.FunctionField r ∈ S := by
    intro r
    have hm : mp₁ (algebraMap A W₁.toAffine.FunctionField r) =
        algebraMap ℂ L'.weierstrassCurve.toAffine.FunctionField (r : ℂ) :=
      FunctionField.map_algebraMap _ _ r
    have hm0 : mp (algebraMap A W₀.toAffine.FunctionField r) =
        algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField (r : ℂ) :=
      FunctionField.map_algebraMap _ _ r
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨algebraMap A W₀.toAffine.FunctionField r, ?_⟩
    rw [RingHom.comp_apply, hm, hm0]
    exact ((scalarIsogeny a h).fieldPullback.commutes (r : ℂ)).symm
  have hx : genericX W₁.toAffine ∈ S := by
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨aeval (genericX W₀.toAffine) N' / aeval (genericX W₀.toAffine) D', ?_⟩
    rw [RingHom.comp_apply, hmapx₁]
    erw [hu]
    rw [map_div₀, hmp, hmp]
  have hy : genericY W₁.toAffine ∈ S := by
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨aeval (genericX W₀.toAffine) (derivative N' * D' - N' * derivative D') /
      aeval (genericX W₀.toAffine) D' ^ 2 * genericY W₀.toAffine /
        algebraMap A W₀.toAffine.FunctionField ⟨c, hcA⟩, ?_⟩
    rw [RingHom.comp_apply, hmapy₁]
    erw [hv]
    rw [map_div₀, map_mul, map_div₀, map_pow, hmp, hmp, hmapy, hmpc, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.derivative_map, Polynomial.derivative_map]
  have htop : ∀ z, z ∈ S := by
    intro z
    have hz : z ∈ (IntermediateField.adjoin A
        {genericX W₁.toAffine, genericY W₁.toAffine}).toSubfield := by
      rw [adjoin_genericX_genericY_eq_top]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hz
    refine (Subfield.closure_le.mpr ?_) hz
    rintro w (⟨r, rfl⟩ | hw)
    · exact hconst r
    · rcases hw with rfl | rfl
      · exact hx
      · exact hy
  refine Isogeny.existsUnique_map_eq_of_fieldPullback_mem_range W₀ W₁ (K := ℂ)
    (scalarIsogeny a h) fun z ↦ ?_
  exact htop z


/-- **Descent of a scalar isogeny `ℂ/Λ → ℂ/Λ'` to a subfield `A` carrying a model of its
`x`-coordinate and its differential constant.** -/
theorem existsUnique_descent_scalarIsogeny₂_of_model (A : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ A)
    (h3 : L.g₃ ∈ A) (h2' : L'.g₂ ∈ A) (h3' : L'.g₃ ∈ A)
    (a : ℂˣ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) (N' D' : A[X]) (hD'0 : D' ≠ 0)
    (hND : N'.map (algebraMap A ℂ) * (scalarIsogeny a h).xRatFunc.denom =
      (scalarIsogeny a h).xRatFunc.num * D'.map (algebraMap A ℂ))
    (hcA' : ∀ c : ℂ, (scalarIsogeny a h).pullbackDifferential
      (invariantDifferential L'.weierstrassCurve.toAffine) =
        c • invariantDifferential L.weierstrassCurve.toAffine → c ∈ A) :
    ∃! ψ : Isogeny (latticeCurveOver L A h2 h3).toAffine (latticeCurveOver L' A h2' h3').toAffine,
      ψ.map (algebraMap A ℂ) = scalarIsogeny a h := by
  classical
  obtain ⟨c, hc, -⟩ := (scalarIsogeny a h).existsUnique_pullbackDifferential_invariantDifferential_eq_smul
  have hcA : c ∈ A := hcA' c hc
  have hc0 : c ≠ 0 := Isogeny.ne_zero_of_pullbackDifferential_eq_smul _ hc
  have hD'ℂ : D'.map (algebraMap A ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap A ℂ).injective).mpr hD'0
  have hu : (scalarIsogeny a h).fieldPullback (genericX L'.weierstrassCurve.toAffine) =
      aeval (genericX L.weierstrassCurve.toAffine) (N'.map (algebraMap A ℂ)) /
        aeval (genericX L.weierstrassCurve.toAffine) (D'.map (algebraMap A ℂ)) := by
    rw [fieldPullback_genericX_eq_aeval_div, div_eq_div_iff
      (aeval_genericX_ne_zero (RatFunc.denom_ne_zero _)) (aeval_genericX_ne_zero hD'ℂ),
      ← map_mul, ← map_mul, hND, mul_comm]
  have hv := fieldPullback_genericY_eq₂ (W := L.weierstrassCurve.toAffine)
    (W' := L'.weierstrassCurve.toAffine) (by simp) (by simp) (by simp) (by simp)
    (scalarIsogeny a h) hD'ℂ hu hc0 hc
  set W₀ := latticeCurveOver L A h2 h3
  set W₁ := latticeCurveOver L' A h2' h3'
  have hfg := FunctionField.map_comp_algebraMap W₀.toAffine (algebraMap A ℂ)
  let mp : W₀.toAffine.FunctionField →+* L.weierstrassCurve.toAffine.FunctionField :=
    FunctionField.map W₀.toAffine (algebraMap A ℂ)
  let mp₁ : W₁.toAffine.FunctionField →+* L'.weierstrassCurve.toAffine.FunctionField :=
    FunctionField.map W₁.toAffine (algebraMap A ℂ)
  let g : W₁.toAffine.FunctionField →+* L.weierstrassCurve.toAffine.FunctionField :=
    (scalarIsogeny a h).fieldPullback.toRingHom.comp mp₁
  have hmapx : mp (genericX W₀.toAffine) = genericX L.weierstrassCurve.toAffine :=
    FunctionField.map_genericX _ _
  have hmapy : mp (genericY W₀.toAffine) = genericY L.weierstrassCurve.toAffine :=
    FunctionField.map_genericY _ _
  have hmapx₁ : mp₁ (genericX W₁.toAffine) = genericX L'.weierstrassCurve.toAffine :=
    FunctionField.map_genericX _ _
  have hmapy₁ : mp₁ (genericY W₁.toAffine) = genericY L'.weierstrassCurve.toAffine :=
    FunctionField.map_genericY _ _
  let S : Subfield W₁.toAffine.FunctionField := (mp.fieldRange).comap g
  have hmp : ∀ p : A[X], mp (aeval (genericX W₀.toAffine) p) =
      aeval (genericX L.weierstrassCurve.toAffine) (p.map (algebraMap A ℂ)) := fun p ↦ by
    rw [← hmapx]; exact map_aeval_eq _ _ hfg _ p
  have hmpc : mp (algebraMap A W₀.toAffine.FunctionField ⟨c, hcA⟩) =
      algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField c :=
    FunctionField.map_algebraMap _ _ _
  have hconst : ∀ r : A, algebraMap A W₁.toAffine.FunctionField r ∈ S := by
    intro r
    have hm : mp₁ (algebraMap A W₁.toAffine.FunctionField r) =
        algebraMap ℂ L'.weierstrassCurve.toAffine.FunctionField (r : ℂ) :=
      FunctionField.map_algebraMap _ _ r
    have hm0 : mp (algebraMap A W₀.toAffine.FunctionField r) =
        algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField (r : ℂ) :=
      FunctionField.map_algebraMap _ _ r
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨algebraMap A W₀.toAffine.FunctionField r, ?_⟩
    rw [RingHom.comp_apply, hm, hm0]
    exact ((scalarIsogeny a h).fieldPullback.commutes (r : ℂ)).symm
  have hx : genericX W₁.toAffine ∈ S := by
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨aeval (genericX W₀.toAffine) N' / aeval (genericX W₀.toAffine) D', ?_⟩
    rw [RingHom.comp_apply, hmapx₁]
    erw [hu]
    rw [map_div₀, hmp, hmp]
  have hy : genericY W₁.toAffine ∈ S := by
    rw [Subfield.mem_comap, RingHom.mem_fieldRange]
    refine ⟨aeval (genericX W₀.toAffine) (derivative N' * D' - N' * derivative D') /
      aeval (genericX W₀.toAffine) D' ^ 2 * genericY W₀.toAffine /
        algebraMap A W₀.toAffine.FunctionField ⟨c, hcA⟩, ?_⟩
    rw [RingHom.comp_apply, hmapy₁]
    erw [hv]
    rw [map_div₀, map_mul, map_div₀, map_pow, hmp, hmp, hmapy, hmpc, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.derivative_map, Polynomial.derivative_map]
  have htop : ∀ z, z ∈ S := by
    intro z
    have hz : z ∈ (IntermediateField.adjoin A
        {genericX W₁.toAffine, genericY W₁.toAffine}).toSubfield := by
      rw [adjoin_genericX_genericY_eq_top]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hz
    refine (Subfield.closure_le.mpr ?_) hz
    rintro w (⟨r, rfl⟩ | hw)
    · exact hconst r
    · rcases hw with rfl | rfl
      · exact hx
      · exact hy
  refine Isogeny.existsUnique_map_eq_of_fieldPullback_mem_range W₀ W₁ (K := ℂ)
    (scalarIsogeny a h) fun z ↦ ?_
  exact htop z

end AnalyticCM

end VasiuICM.TauCetiBridge
