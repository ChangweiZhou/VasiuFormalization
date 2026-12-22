import RequestProject.Vasiu.EisensteinTauLattice
import RequestProject.Vasiu.StandardModularSpecialLatticeJValues
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Surjectivity of the lattice `j`-invariant

`StandardModularLatticeJRigidity.latticeJInvariant_injective` shows that the
`j`-invariant of a complex period lattice is injective on homothety classes.  This
file proves the remaining half of the comparison, the classical **uniformization**
statement: every complex number is the `j`-invariant of a complex period lattice.

The argument is the classical open/closed one for `τ ↦ j ⟨1, τ⟩` on the upper half
plane:

* `jTau` is holomorphic (`EisensteinTauLattice.differentiableOn_tauPair_G`), and it is
  not constant, since `j ⟨1, i⟩ = 1728` and `j ⟨1, exp (iπ/3)⟩ = 0`
  (`StandardModularSpecialLatticeJValues`); by the open mapping theorem its image is
  open;
* `‖jTau τ‖ → ∞` as `Im τ → ∞`, because the discriminant `g₂³ - 27 g₃²` tends to `0`
  at the cusp while `g₂³` tends to `64 π¹² / 27 ≠ 0`;
* `jTau` is invariant under `SL(2, ℤ)`, because `⟨1, γ τ⟩` and `⟨1, τ⟩` are homothetic
  lattices; so by Mathlib's fundamental domain the image of `jTau` is covered by the
  image of a compact piece of the fundamental domain together with points of large
  norm, and it is therefore closed.

Since `ℂ` is connected, the image is everything.

Main results:

* `jTau_surjective` — every complex number is `j ⟨1, τ⟩` for some `τ` in the upper
  half plane;
* `latticeJInvariant_surjective`, `latticeJInvariant_bijective` — the lattice
  `j`-invariant is a bijection from complex period lattices up to homothety onto `ℂ`.
-/

namespace VasiuICM
namespace LatticeJSurjectivity

open Complex Filter Topology
open UpperHalfPlane hiding I
open EisensteinTauLattice
open StandardModularJLine
open StandardModularEllipticLatticeModuli
open StandardModularPeriodJInvariant
open StandardModularSpecialLatticeJValues
open StandardModularLatticeDiscriminant

noncomputable section

/-! ### The `j`-invariant as a function on the upper half plane -/

/-- The `j`-invariant of the period lattice `⟨1, τ⟩`. -/
def jTau (τ : ℍ) : ℂ :=
  latticeJInvariant (Quotient.mk periodLatticeSetoid (tauPair τ))

/-- The discriminant of `⟨1, τ⟩` is nonzero. -/
theorem delta_tauPair_ne_zero (τ : ℍ) :
    (tauPair τ).g₂ ^ 3 - 27 * (tauPair τ).g₃ ^ 2 ≠ 0 :=
  lattice_delta_ne_zero _

theorem jTau_eq (τ : ℍ) :
    jTau τ = 1728 * (tauPair τ).g₂ ^ 3 / ((tauPair τ).g₂ ^ 3 - 27 * (tauPair τ).g₃ ^ 2) := by
  rw [jTau, latticeJInvariant_mk, periodModel_j]

/-! ### The `j`-invariant is unbounded at the cusp -/

theorem tendsto_norm_jTau : Tendsto (fun τ : ℍ => ‖jTau τ‖) atImInfty atTop := by
  have hnum : Tendsto (fun τ : ℍ => 1728 * (tauPair τ).g₂ ^ 3) atImInfty
      (𝓝 (1728 * (64 * (Real.pi : ℂ) ^ 12 / 27))) := tendsto_tauPair_g₂_cube.const_mul _
  have hden : Tendsto (fun τ : ℍ => (tauPair τ).g₂ ^ 3 - 27 * (tauPair τ).g₃ ^ 2) atImInfty (𝓝 0) :=
    tendsto_tauPair_delta
  have hC : (1728 : ℂ) * (64 * (Real.pi : ℂ) ^ 12 / 27) ≠ 0 :=
    mul_ne_zero (by norm_num) cusp_g₂_cube_ne_zero
  have h1 : Tendsto (fun τ : ℍ => ‖1728 * (tauPair τ).g₂ ^ 3‖) atImInfty
      (𝓝 ‖(1728 : ℂ) * (64 * (Real.pi : ℂ) ^ 12 / 27)‖) := hnum.norm
  have h2 : Tendsto (fun τ : ℍ => ‖(tauPair τ).g₂ ^ 3 - 27 * (tauPair τ).g₃ ^ 2‖) atImInfty
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using! hden.norm) ?_
    filter_upwards with τ using norm_pos_iff.mpr (delta_tauPair_ne_zero τ)
  have h3 : Tendsto (fun τ : ℍ => ‖(tauPair τ).g₂ ^ 3 - 27 * (tauPair τ).g₃ ^ 2‖⁻¹) atImInfty
      atTop := tendsto_inv_nhdsGT_zero.comp h2
  have h4 := Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hC) h1 h3
  simp only [jTau_eq]
  simpa [norm_div, div_eq_mul_inv] using! h4

/-! ### Holomorphy -/

theorem differentiableOn_jTau :
    DifferentiableOn ℂ (fun z : ℂ => jTau (ofComplex z)) upperHalfPlaneSet := by
  have hg₂ : DifferentiableOn ℂ (fun z : ℂ => (tauPair (ofComplex z)).g₂) upperHalfPlaneSet := by
    have h := differentiableOn_tauPair_G (k := 4) (by norm_num)
    exact (h.const_mul (60 : ℂ))
  have hg₃ : DifferentiableOn ℂ (fun z : ℂ => (tauPair (ofComplex z)).g₃) upperHalfPlaneSet := by
    have h := differentiableOn_tauPair_G (k := 6) (by norm_num)
    exact (h.const_mul (140 : ℂ))
  have hden : ∀ z ∈ upperHalfPlaneSet,
      (tauPair (ofComplex z)).g₂ ^ 3 - 27 * (tauPair (ofComplex z)).g₃ ^ 2 ≠ 0 :=
    fun z _ => delta_tauPair_ne_zero _
  have heq : (fun z : ℂ => jTau (ofComplex z)) = fun z : ℂ =>
      1728 * (tauPair (ofComplex z)).g₂ ^ 3 /
        ((tauPair (ofComplex z)).g₂ ^ 3 - 27 * (tauPair (ofComplex z)).g₃ ^ 2) := by
    funext z; exact jTau_eq _
  rw [heq]
  exact (((hg₂.pow 3).const_mul _).div ((hg₂.pow 3).sub ((hg₃.pow 2).const_mul _)) hden)

theorem analyticOnNhd_jTau :
    AnalyticOnNhd ℂ (fun z : ℂ => jTau (ofComplex z)) upperHalfPlaneSet :=
  differentiableOn_jTau.analyticOnNhd isOpen_upperHalfPlaneSet

theorem continuousOn_jTau :
    ContinuousOn (fun z : ℂ => jTau (ofComplex z)) upperHalfPlaneSet :=
  differentiableOn_jTau.continuousOn

/-! ### Invariance under the modular group -/

/-- Möbius-transformed period lattices are homothetic. -/
theorem isHomothetic_moebius (τ τ' : ℍ) (a b c d : ℤ) (D : ℂ) (hD : D ≠ 0)
    (hdetC : (a : ℂ) * d - b * c = 1) (hDdef : D = (c : ℂ) * (τ : ℂ) + d)
    (hcoe : (τ' : ℂ) = ((a : ℂ) * (τ : ℂ) + b) / D) :
    IsHomothetic (tauPair τ') (tauPair τ) := by
  refine ⟨D⁻¹, inv_ne_zero hD, ?_⟩
  intro w
  simp only [PeriodPair.mem_lattice, tauPair, hcoe]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨a * m - b * n, d * n - c * m, ?_⟩
    push_cast
    field_simp
    rw [hDdef]
    linear_combination ((m : ℂ) + (n : ℂ) * (τ : ℂ)) * hdetC
  · rintro ⟨m, n, h⟩
    field_simp at h
    refine ⟨d * m + b * n, c * m + a * n, ?_⟩
    push_cast
    rw [hDdef] at h
    linear_combination h

theorem denom_ne_zero (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
  have hdet : (γ 0 0) * (γ 1 1) - (γ 0 1) * (γ 1 0) = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  intro h
  rcases eq_or_ne (γ 1 0) 0 with hc | hc
  · have hd : ((γ 1 1 : ℤ) : ℂ) = 0 := by simpa [hc] using! h
    have hd' : (γ 1 1) = 0 := by exact_mod_cast hd
    rw [hc, hd'] at hdet; simp at hdet
  · have him : (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)).im
        = ((γ 1 0 : ℤ) : ℝ) * τ.im := by simp
    rw [h] at him
    simp at him
    rcases him with h1 | h2
    · exact hc (by exact_mod_cast h1)
    · exact absurd h2 (ne_of_gt τ.im_pos)

theorem isHomothetic_tauPair_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    IsHomothetic (tauPair (γ • τ)) (tauPair τ) := by
  have hdet : (γ 0 0) * (γ 1 1) - (γ 0 1) * (γ 1 0) = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  have hcoe : ((γ • τ : ℍ) : ℂ)
      = (((γ 0 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 0 1 : ℤ) : ℂ)) /
        (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]; norm_num
  exact isHomothetic_moebius τ (γ • τ) (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) _
    (denom_ne_zero γ τ) (by exact_mod_cast hdet) rfl hcoe

theorem jTau_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    jTau (γ • τ) = jTau τ :=
  (StandardModularLatticeJRigidity.latticeJInvariant_eq_iff_isHomothetic _ _).2
    (isHomothetic_tauPair_smul γ τ)

/-! ### Two values of `jTau` -/

theorem jTau_I : jTau ⟨Complex.I, by simp⟩ = 1728 := by
  have h : tauPair ⟨Complex.I, by simp⟩ = gaussianPair := rfl
  rw [jTau, h, latticeJInvariant_gaussianPair]

theorem zeta_im_pos : 0 < zeta.im := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  show (0 : ℝ) < Real.sqrt 3 / 2
  positivity

theorem jTau_zeta : jTau ⟨zeta, zeta_im_pos⟩ = 0 := by
  have h : tauPair ⟨zeta, zeta_im_pos⟩ = eisensteinPair := rfl
  rw [jTau, h, latticeJInvariant_eisensteinPair]

theorem jTau_not_constant :
    ¬ ∃ w : ℂ, ∀ z ∈ upperHalfPlaneSet, jTau (ofComplex z) = w := by
  rintro ⟨w, hw⟩
  have h1 : jTau (ofComplex (Complex.I : ℂ)) = w := hw Complex.I (by simp)
  have h2 : jTau (ofComplex (zeta : ℂ)) = w := hw zeta zeta_im_pos
  rw [show ofComplex (Complex.I : ℂ) = (⟨Complex.I, by simp⟩ : ℍ) from
    UpperHalfPlane.ofComplex_apply ⟨Complex.I, by simp⟩, jTau_I] at h1
  rw [show ofComplex (zeta : ℂ) = (⟨zeta, zeta_im_pos⟩ : ℍ) from
    UpperHalfPlane.ofComplex_apply ⟨zeta, zeta_im_pos⟩, jTau_zeta] at h2
  rw [← h1] at h2
  norm_num at h2

/-! ### The image of `jTau` -/

theorem range_jTau_eq_image :
    Set.range jTau = (fun z : ℂ => jTau (ofComplex z)) '' upperHalfPlaneSet := by
  ext u
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : ℂ), τ.2,
      congrArg jTau (UpperHalfPlane.ofComplex_apply τ)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨ofComplex z, rfl⟩

theorem isOpen_range_jTau : IsOpen (Set.range jTau) := by
  have hpre : IsPreconnected (upperHalfPlaneSet : Set ℂ) :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases analyticOnNhd_jTau.is_constant_or_isOpen hpre with hconst | hopen
  · exact absurd hconst jTau_not_constant
  · rw [range_jTau_eq_image]
    exact hopen _ subset_rfl isOpen_upperHalfPlaneSet

/-- The compact piece of the fundamental domain with `Im τ ≤ Y`. -/
def fdPiece (Y : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| ≤ 1 / 2 ∧ Real.sqrt 3 / 2 ≤ z.im ∧ z.im ≤ Y}

theorem isCompact_fdPiece (Y : ℝ) : IsCompact (fdPiece Y) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hset : fdPiece Y = {z : ℂ | |z.re| ≤ 1 / 2} ∩
        ({z : ℂ | Real.sqrt 3 / 2 ≤ z.im} ∩ {z : ℂ | z.im ≤ Y}) := rfl
    rw [hset]
    exact IsClosed.inter (isClosed_le (continuous_abs.comp continuous_re) continuous_const)
      (IsClosed.inter (isClosed_le continuous_const continuous_im)
        (isClosed_le continuous_im continuous_const))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 / 2 + |Y|, fun z hz => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hz
    simp only [Metric.mem_closedBall, Complex.dist_eq, sub_zero]
    have h4 : |z.im| ≤ |Y| := by
      rw [abs_of_nonneg (le_trans (by positivity) h2)]
      exact le_trans h3 (le_abs_self Y)
    calc ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
      _ ≤ 1 / 2 + |Y| := by linarith

theorem fdPiece_subset (Y : ℝ) : fdPiece Y ⊆ upperHalfPlaneSet := by
  rintro z ⟨-, h2, -⟩
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact lt_of_lt_of_le (by positivity) h2

/-- A point of Mathlib's fundamental domain has imaginary part at least `√3/2`. -/
theorem sqrt_three_div_two_le_im {σ : ℍ} (hσ : σ ∈ ModularGroup.fd) : Real.sqrt 3 / 2 ≤ σ.im := by
  obtain ⟨h1, h2⟩ := hσ
  have hre : σ.re ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp h2
    nlinarith [this.1, this.2]
  have hnormSq : σ.re ^ 2 + σ.im ^ 2 = Complex.normSq (σ : ℂ) := by
    simp [Complex.normSq_apply]; ring
  have him2 : 3 / 4 ≤ σ.im ^ 2 := by
    have : (1 : ℝ) ≤ σ.re ^ 2 + σ.im ^ 2 := by rw [hnormSq]; exact h1
    linarith
  have hpos : 0 < σ.im := σ.im_pos
  nlinarith [Real.sq_sqrt (by norm_num : (3 : ℝ) ≥ 0), Real.sqrt_nonneg 3]

theorem isClosed_range_jTau : IsClosed (Set.range jTau) := by
  rw [← closure_subset_iff_isClosed]
  intro w hw
  set R : ℝ := ‖w‖ + 1 with hR
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : ℝ, ∀ τ : ℍ, Y0 ≤ τ.im → R ≤ ‖jTau τ‖ := by
    have h := tendsto_norm_jTau.eventually_ge_atTop R
    change {τ : ℍ | R ≤ ‖jTau τ‖} ∈ atImInfty at h
    rw [UpperHalfPlane.atImInfty_mem] at h
    exact h
  set Y : ℝ := max Y0 1 with hY
  have hsub : Set.range jTau ⊆
      ((fun z : ℂ => jTau (ofComplex z)) '' fdPiece Y) ∪ {u : ℂ | R ≤ ‖u‖} := by
    rintro u ⟨τ, rfl⟩
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
    set σ : ℍ := γ • τ with hσdef
    have hval : jTau σ = jTau τ := jTau_smul γ τ
    by_cases him : σ.im ≤ Y
    · left
      refine ⟨(σ : ℂ), ⟨?_, ?_, him⟩, ?_⟩
      · exact hγ.2
      · exact sqrt_three_div_two_le_im hγ
      · exact (congrArg jTau (UpperHalfPlane.ofComplex_apply σ)).trans hval
    · right
      push_neg at him
      have h1 : Y0 ≤ σ.im := le_trans (le_max_left _ _) him.le
      have := hY0 σ h1
      rw [hval] at this
      exact this
  have hclosed : IsClosed (((fun z : ℂ => jTau (ofComplex z)) '' fdPiece Y) ∪
      {u : ℂ | R ≤ ‖u‖}) := by
    refine IsClosed.union ?_ (isClosed_le continuous_const continuous_norm)
    exact ((isCompact_fdPiece Y).image_of_continuousOn
      (continuousOn_jTau.mono (fdPiece_subset Y))).isClosed
  have hmem := closure_minimal hsub hclosed hw
  rcases hmem with hmem | hmem
  · obtain ⟨z, hz, hzw⟩ := hmem
    exact ⟨ofComplex z, hzw⟩
  · exfalso
    have : R ≤ ‖w‖ := hmem
    rw [hR] at this
    linarith

/-! ### Surjectivity -/

theorem jTau_surjective : Function.Surjective jTau := by
  have hclopen : IsClopen (Set.range jTau) := ⟨isClosed_range_jTau, isOpen_range_jTau⟩
  rcases isClopen_iff.mp hclopen with h | h
  · exfalso
    have : (jTau ⟨Complex.I, by simp⟩) ∈ Set.range jTau := ⟨_, rfl⟩
    rw [h] at this
    exact this
  · intro c
    have : c ∈ Set.range jTau := by rw [h]; trivial
    exact this

/-- **Every complex number is the `j`-invariant of a complex period lattice.** -/
theorem latticeJInvariant_surjective : Function.Surjective latticeJInvariant := by
  intro c
  obtain ⟨τ, hτ⟩ := jTau_surjective c
  exact ⟨Quotient.mk periodLatticeSetoid (tauPair τ), hτ⟩

/-- The lattice `j`-invariant is a bijection onto `ℂ`. -/
theorem latticeJInvariant_bijective : Function.Bijective latticeJInvariant :=
  ⟨StandardModularLatticeJRigidity.latticeJInvariant_injective, latticeJInvariant_surjective⟩

/-- Every complex elliptic moduli class is represented by a period lattice. -/
theorem moduliClass_surjective : Function.Surjective moduliClass := by
  intro E
  obtain ⟨x, hx⟩ := latticeJInvariant_surjective (moduliJInvariant E)
  exact ⟨x, moduliJInvariant_injective hx⟩

/-- Period lattices up to homothety classify complex elliptic curves up to
Weierstrass variable change. -/
noncomputable def periodLatticeModuliEquivComplexEllipticModuli :
    PeriodLatticeModuli ≃ ComplexEllipticModuli :=
  Equiv.ofBijective moduliClass
    ⟨StandardModularLatticeJRigidity.moduliClass_injective, moduliClass_surjective⟩

end

end LatticeJSurjectivity
end VasiuICM
