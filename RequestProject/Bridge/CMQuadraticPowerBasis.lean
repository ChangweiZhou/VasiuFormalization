import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic ring of integers as a monogenic `ℤ`-power basis

For an imaginary quadratic number field `E` (`Module.finrank ℚ E = 2` with a non-real complex
embedding `ι : E →+* ℂ`), `𝓞 E` admits a `ℤ`-power basis `pb : PowerBasis ℤ (𝓞 E)` of degree `2`
whose generator `ω = pb.gen` satisfies `ω ^ 2 - b * ω + c = 0` with `b ≠ 0` and `b ^ 2 - 4 * c < 0`.
-/

noncomputable section

open NumberField

namespace VasiuICM.TauCetiBridge.QuadraticPowerBasis

/-- If `(d : 𝓞 E)` divides `1` in `𝓞 E` for `d : ℤ`, then `d` is a unit in `ℤ` (`IsUnit d`). -/
private theorem isUnit_int_of_dvd_one_ringOfIntegers {E : Type*} [Field E] [NumberField E]
    {d : ℤ} {y : 𝓞 E} (h : (d : 𝓞 E) * y = 1) : IsUnit d := by
  have hd0 : (d : ℚ) ≠ 0 := by
    rintro hd
    have hdZ : d = 0 := by exact_mod_cast hd
    rw [hdZ, Int.cast_zero, zero_mul] at h
    exact zero_ne_one h
  have hyE : algebraMap (𝓞 E) E y = algebraMap ℚ E ((d : ℚ)⁻¹) := by
    have hE := congrArg (algebraMap (𝓞 E) E) h
    rw [map_mul, map_intCast, map_one] at hE
    have hdE : (d : E) ≠ 0 := by exact_mod_cast hd0
    apply mul_left_cancel₀ hdE
    rw [hE, map_inv₀, map_intCast, mul_inv_cancel₀ hdE]
  have hintE : IsIntegral ℤ (algebraMap ℚ E ((d : ℚ)⁻¹)) := by
    rw [← hyE]
    exact IsIntegral.algebraMap (RingOfIntegers.isIntegral y)
  obtain ⟨P, hPmonic, hP⟩ := hintE
  have hPQ : Polynomial.aeval ((d : ℚ)⁻¹) P = 0 := by
    apply (algebraMap ℚ E).injective
    rw [map_zero]
    have : (algebraMap ℚ E) (Polynomial.aeval ((d : ℚ)⁻¹) P) =
        Polynomial.aeval (algebraMap ℚ E ((d : ℚ)⁻¹)) P := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℚ E) ((d : ℚ)⁻¹) P).symm
    rw [this, Polynomial.aeval_def, hP]
  have hintQ : IsIntegral ℤ ((d : ℚ)⁻¹) := ⟨P, hPmonic, hPQ⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  have hzr : (z : ℚ) = (d : ℚ)⁻¹ := hz
  have hdz : (d : ℚ) * (z : ℚ) = 1 := by
    rw [hzr, mul_inv_cancel₀ hd0]
  have hdzZ : d * z = 1 := by exact_mod_cast hdz
  exact isUnit_iff_exists_inv.mpr ⟨z, hdzZ⟩

/-- Every rank-2 ring of integers `𝓞 E` has a `ℤ`-basis `{1, ω₀}`. -/
private theorem exists_one_basis_ringOfIntegers (E : Type*) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = 2) :
    ∃ B : Module.Basis (Fin 2) ℤ (𝓞 E), B 0 = 1 := by
  let B₀ : Module.Basis (Fin 2) ℤ (𝓞 E) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 E) (by rw [RingOfIntegers.rank, hE])
  set m₀ : ℤ := B₀.repr 1 0
  set m₁ : ℤ := B₀.repr 1 1
  have h1 : (1 : 𝓞 E) = m₀ • B₀ 0 + m₁ • B₀ 1 := by
    have hs := B₀.sum_repr 1
    rw [Fin.sum_univ_two] at hs
    exact hs.symm
  set g : ℤ := (Int.gcd m₀ m₁ : ℤ)
  have hg0 : g ∣ m₀ := Int.gcd_dvd_left m₀ m₁
  have hg1 : g ∣ m₁ := Int.gcd_dvd_right m₀ m₁
  obtain ⟨m₀', hm₀'⟩ := hg0
  obtain ⟨m₁', hm₁'⟩ := hg1
  have hg_unit : IsUnit g := by
    refine isUnit_int_of_dvd_one_ringOfIntegers (E := E) (y := m₀' • B₀ 0 + m₁' • B₀ 1) ?_
    have : (g : 𝓞 E) * (m₀' • B₀ 0 + m₁' • B₀ 1) = (g * m₀') • B₀ 0 + (g * m₁') • B₀ 1 := by
      simp only [← zsmul_eq_mul, smul_add, mul_smul]
    rw [this, ← hm₀', ← hm₁', ← h1]
  have hgcd1 : Int.gcd m₀ m₁ = 1 := by
    rcases Int.isUnit_iff.mp hg_unit with h | h
    · exact Int.ofNat_inj.mp h
    · omega
  have hcop : IsCoprime m₀ m₁ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd1
  obtain ⟨u, v, huv⟩ := hcop
  set ω₀ : 𝓞 E := (-v) • B₀ 0 + u • B₀ 1
  have hli : LinearIndependent ℤ ![(1 : 𝓞 E), ω₀] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hcomb : (a * m₀ - b * v) • B₀ 0 + (a * m₁ + b * u) • B₀ 1 = 0 := by
      have : a • (1 : 𝓞 E) + b • ω₀ =
          (a * m₀ - b * v) • B₀ 0 + (a * m₁ + b * u) • B₀ 1 := by
        rw [h1]
        change a • (m₀ • B₀ 0 + m₁ • B₀ 1) + b • ((-v) • B₀ 0 + u • B₀ 1) = _
        simp only [smul_add, smul_smul]
        module
      rwa [← this]
    have hrepr0 := congrArg B₀.repr hcomb
    rw [map_add, map_smul, map_smul, B₀.repr_self, B₀.repr_self, map_zero] at hrepr0
    have h0 : a * m₀ - b * v = 0 := by
      simpa using congrArg (fun f => f 0) hrepr0
    have h1' : a * m₁ + b * u = 0 := by
      simpa using congrArg (fun f => f 1) hrepr0
    refine ⟨?_, ?_⟩
    · linear_combination u * h0 + v * h1' - a * huv
    · linear_combination m₀ * h1' - m₁ * h0 - b * huv
  have hspan : Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω₀]) = ⊤ := by
    rw [eq_top_iff, ← B₀.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1_mem : (1 : 𝓞 E) ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω₀]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hω_mem : ω₀ ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω₀]) :=
      Submodule.subset_span ⟨1, rfl⟩
    fin_cases i
    · change B₀ 0 ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω₀])
      have hB0 : B₀ 0 = u • (1 : 𝓞 E) - m₁ • ω₀ := by
        rw [h1]
        have hcoeff : u * m₀ + m₁ * v = 1 := by linear_combination huv
        calc B₀ 0 = (1 : ℤ) • B₀ 0 := (one_smul _ _).symm
          _ = (u * m₀ + m₁ * v) • B₀ 0 := by rw [hcoeff]
          _ = u • (m₀ • B₀ 0 + m₁ • B₀ 1) - m₁ • ((-v) • B₀ 0 + u • B₀ 1) := by module
      rw [hB0]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ u h1_mem) (Submodule.smul_mem _ m₁ hω_mem)
    · change B₀ 1 ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω₀])
      have hB1 : B₀ 1 = v • (1 : 𝓞 E) + m₀ • ω₀ := by
        rw [h1]
        have hcoeff : v * m₁ + m₀ * u = 1 := by linear_combination huv
        calc B₀ 1 = (1 : ℤ) • B₀ 1 := (one_smul _ _).symm
          _ = (v * m₁ + m₀ * u) • B₀ 1 := by rw [hcoeff]
          _ = v • (m₀ • B₀ 0 + m₁ • B₀ 1) + m₀ • ((-v) • B₀ 0 + u • B₀ 1) := by module
      rw [hB1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ v h1_mem) (Submodule.smul_mem _ m₀ hω_mem)
  refine ⟨Module.Basis.mk hli hspan.ge, ?_⟩
  simp [Module.Basis.mk_apply]

/-- **Step A.** The ring of integers `𝓞 E` of an imaginary quadratic field admits a `ℤ`-power basis
of degree `2` whose generator satisfies `ω ^ 2 - b * ω + c = 0` with `b ≠ 0` and
`b ^ 2 - 4 * c < 0`. -/
theorem exists_powerBasis_quadratic (E : Type*) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = 2) (ι : E →+* ℂ) (hι : ∃ e : E, (ι e).im ≠ 0) :
    ∃ (pb : PowerBasis ℤ (𝓞 E)) (b c : ℤ),
      pb.dim = 2 ∧ b ≠ 0 ∧ b ^ 2 - 4 * c < 0 ∧ pb.gen ^ 2 - b * pb.gen + c = 0 := by
  obtain ⟨B₁, hB₁0⟩ := exists_one_basis_ringOfIntegers E hE
  set ω₀ : 𝓞 E := B₁ 1
  -- Shift by `1` if the trace coefficient `b₀` of `ω₀²` vanishes.
  set b₀ : ℤ := B₁.repr (ω₀ ^ 2) 1
  set c₀ : ℤ := -B₁.repr (ω₀ ^ 2) 0
  have hω₀_eq : ω₀ ^ 2 - b₀ * ω₀ + c₀ = 0 := by
    have hs := B₁.sum_repr (ω₀ ^ 2)
    rw [Fin.sum_univ_two, hB₁0] at hs
    change B₁.repr (ω₀ ^ 2) 0 • (1 : 𝓞 E) + B₁.repr (ω₀ ^ 2) 1 • ω₀ = ω₀ ^ 2 at hs
    simp only [zsmul_eq_mul, mul_one] at hs
    dsimp only [b₀, c₀]
    push_cast
    linear_combination -hs
  set shift : ℤ := if b₀ = 0 then 1 else 0
  set ω : 𝓞 E := ω₀ + shift
  set b : ℤ := b₀ + 2 * shift
  set c : ℤ := c₀ + shift ^ 2 + b₀ * shift
  have hb0 : b ≠ 0 := by
    dsimp only [b, shift]
    split_ifs with h
    · omega
    · omega
  have hω_eq : ω ^ 2 - b * ω + c = 0 := by
    dsimp only [ω, b, c]
    push_cast
    linear_combination hω₀_eq
  have hli : LinearIndependent ℤ ![(1 : 𝓞 E), ω] := by
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have hcomb : (x + y * shift) • B₁ 0 + y • B₁ 1 = 0 := by
      calc (x + y * shift) • B₁ 0 + y • B₁ 1
          = x • B₁ 0 + y • (B₁ 1 + shift • B₁ 0) := by module
        _ = x • (1 : 𝓞 E) + y • (B₁ 1 + (shift : 𝓞 E)) := by rw [hB₁0, zsmul_one shift]
        _ = x • (1 : 𝓞 E) + y • ω := rfl
        _ = 0 := hxy
    have hrepr1 := congrArg B₁.repr hcomb
    rw [map_add, map_smul, map_smul, B₁.repr_self, B₁.repr_self, map_zero] at hrepr1
    have hx : x + y * shift = 0 := by
      simpa using congrArg (fun f => f 0) hrepr1
    have hy : y = 0 := by
      simpa using congrArg (fun f => f 1) hrepr1
    subst hy
    exact ⟨by simpa using hx, rfl⟩
  have hspan : Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω]) = ⊤ := by
    rw [eq_top_iff, ← B₁.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1_mem : (1 : 𝓞 E) ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hω_mem : ω ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω]) :=
      Submodule.subset_span ⟨1, rfl⟩
    fin_cases i
    · change B₁ 0 ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω])
      rw [hB₁0]
      exact h1_mem
    · change B₁ 1 ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞 E), ω])
      have : B₁ 1 = ω - shift • (1 : 𝓞 E) := by
        change B₁ 1 = (B₁ 1 + (shift : 𝓞 E)) - shift • (1 : 𝓞 E)
        simp
      rw [this]
      exact Submodule.sub_mem _ hω_mem (Submodule.smul_mem _ shift h1_mem)
  let B : Module.Basis (Fin 2) ℤ (𝓞 E) := Module.Basis.mk hli hspan.ge
  let pb : PowerBasis ℤ (𝓞 E) :=
    { gen := ω
      dim := 2
      basis := B
      basis_eq_pow := fun i => by
        fin_cases i
        · simp [B, Module.Basis.mk_apply]
        · simp [B, Module.Basis.mk_apply] }
  -- Prove `b² - 4c < 0` using the non-real complex embedding `ι`.
  have him_ω : (ι (algebraMap (𝓞 E) E ω)).im ≠ 0 := by
    intro him0
    obtain ⟨e, he⟩ := hι
    obtain ⟨x, n, hn, hxe⟩ := IsFractionRing.div_surjective (A := 𝓞 E) e
    have hB0 : B 0 = 1 := by simp [B, Module.Basis.mk_apply]
    have hB1 : B 1 = ω := by simp [B, Module.Basis.mk_apply]
    have hreal_int : ∀ z : 𝓞 E, (ι (algebraMap (𝓞 E) E z)).im = 0 := by
      intro z
      have hz := B.sum_repr z
      rw [Fin.sum_univ_two, hB0, hB1] at hz
      rw [← hz]
      simp [zsmul_eq_mul, him0]
    have he_eq : ι e = ι (algebraMap (𝓞 E) E x) / ι (algebraMap (𝓞 E) E (n : 𝓞 E)) := by
      rw [← hxe, map_div₀]
    have hnum_im : (ι (algebraMap (𝓞 E) E x)).im = 0 := hreal_int x
    have hden_im : (ι (algebraMap (𝓞 E) E (n : 𝓞 E))).im = 0 := hreal_int (n : 𝓞 E)
    apply he
    rw [he_eq, Complex.div_im, hnum_im, hden_im]
    ring
  set z : ℂ := ι (algebraMap (𝓞 E) E ω)
  have hzq : z ^ 2 - b * z + c = 0 := by
    have h1 := congrArg (ι.comp (algebraMap (𝓞 E) E)) hω_eq
    simpa [z] using h1
  have hsq : (2 * z - b) ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ) := by
    push_cast
    linear_combination 4 * hzq
  have him_sq := congrArg Complex.im hsq
  have hre_sq := congrArg Complex.re hsq
  simp [sq] at him_sq hre_sq
  have hre0 : 2 * z.re - b = 0 := by
    have : 2 * (2 * z.re - b) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact (him_ω h2).elim
  have hdisc_real : (b : ℝ) ^ 2 - 4 * (c : ℝ) < 0 := by
    have hz_pos : 0 < (2 * z.im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero him_ω)
    nlinarith
  have hdisc_cast : ((b ^ 2 - 4 * c : ℤ) : ℝ) < 0 := by
    push_cast
    exact hdisc_real
  have hdisc : b ^ 2 - 4 * c < 0 := by exact_mod_cast hdisc_cast
  exact ⟨pb, b, c, rfl, hb0, hdisc, hω_eq⟩

end VasiuICM.TauCetiBridge.QuadraticPowerBasis

#print axioms VasiuICM.TauCetiBridge.QuadraticPowerBasis.exists_powerBasis_quadratic
