import RequestProject.Vasiu.StandardModularLatticeJRigidity

/-!
# The two special lattice `j`-invariants

The square (Gaussian) lattice `⟨1, i⟩` and the hexagonal (Eisenstein) lattice
`⟨1, ζ⟩`, `ζ = exp(π i / 3)`, are stable under multiplication by a root of unity, so the
weight formulas of `StandardModularPeriodJInvariant` force

`g₃ ⟨1, i⟩ = 0` and `g₂ ⟨1, ζ⟩ = 0`,

whence `j = 1728` and `j = 0` respectively.  In particular the lattice `j`-invariant
takes at least two values, so it is not constant, and the two lattices are not
homothetic.

Main results:

* `g₃_gaussianPair`, `g₂_eisensteinPair`;
* `latticeJInvariant_gaussianPair`, `latticeJInvariant_eisensteinPair`;
* `gaussianPair_not_isHomothetic_eisensteinPair`.
-/

namespace VasiuICM
namespace StandardModularSpecialLatticeJValues

open StandardModularJLine
open StandardModularEllipticLatticeModuli
open StandardModularPeriodJInvariant
open StandardModularLatticeDiscriminant
open PeriodLatticeRigidity

/-! ### The `j`-invariant of a period model in terms of `g₂` and `g₃` -/

/-- The `j`-invariant of the short Weierstrass model of a period lattice. -/
theorem periodModel_j (L : PeriodPair) :
    letI : (periodModel L).IsElliptic := periodPair_model_isElliptic L
    (periodModel L).j = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  letI : (periodModel L).IsElliptic := periodPair_model_isElliptic L
  have hc₄ : (periodModel L).c₄ = 12 * L.g₂ := by
    simp only [periodModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hΔ : (periodModel L).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [periodModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hc₄, hΔ]
  field_simp
  ring

/-! ### The square lattice -/

private lemma indep_one_I : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have him := congrArg Complex.im hab
  have hre := congrArg Complex.re hab
  simp [Complex.real_smul] at him hre
  exact ⟨hre, him⟩

/-- The square (Gaussian) period lattice `⟨1, i⟩`. -/
noncomputable def gaussianPair : PeriodPair :=
  ⟨1, Complex.I, indep_one_I⟩

private lemma gaussianPair_stable (w : ℂ) :
    w ∈ gaussianPair.lattice ↔ Complex.I * w ∈ gaussianPair.lattice := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [PeriodPair.mem_lattice, gaussianPair]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨-n, m, ?_⟩
    push_cast
    linear_combination (-(n : ℂ)) * hI
  · rintro ⟨m, n, h⟩
    refine ⟨n, -m, ?_⟩
    push_cast
    linear_combination (-Complex.I) * h + ((n : ℂ) - w) * hI

/-- The square lattice has vanishing weight-six invariant. -/
theorem g₃_gaussianPair : gaussianPair.g₃ = 0 := by
  have h := g₃_of_homothety (L := gaussianPair) (K := gaussianPair)
    Complex.I_ne_zero gaussianPair_stable
  have hI6 : (Complex.I ^ 6)⁻¹ = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Complex.I_sq]
    norm_num
  rw [hI6] at h
  linear_combination h / 2

/-! ### The hexagonal lattice -/

/-- The primitive sixth root of unity `exp(π i / 3)`. -/
noncomputable def zeta : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private lemma zeta_im : zeta.im = Real.sqrt 3 / 2 := rfl

private lemma zeta_im_ne_zero : zeta.im ≠ 0 := by
  rw [zeta_im]
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  positivity

private lemma zeta_sq : zeta ^ 2 = zeta - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;>
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zeta] <;>
    nlinarith [h3]

private lemma indep_one_zeta : LinearIndependent ℝ ![(1 : ℂ), zeta] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have him := congrArg Complex.im hab
  have hre := congrArg Complex.re hab
  simp only [Complex.real_smul, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_im,
    Complex.zero_re, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at him hre
  have hb : b = 0 := by
    have : b * zeta.im = 0 := by linarith [him]
    exact (mul_eq_zero.mp this).resolve_right zeta_im_ne_zero
  refine ⟨?_, hb⟩
  rw [hb] at hre
  simp only [zero_mul, add_zero] at hre
  linarith [hre]

/-- The hexagonal (Eisenstein) period lattice `⟨1, ζ⟩`. -/
noncomputable def eisensteinPair : PeriodPair :=
  ⟨1, zeta, indep_one_zeta⟩

private lemma zeta_ne_zero : zeta ≠ 0 := by
  intro h
  exact zeta_im_ne_zero (by rw [h]; simp)

private lemma eisensteinPair_stable (w : ℂ) :
    w ∈ eisensteinPair.lattice ↔ zeta * w ∈ eisensteinPair.lattice := by
  simp only [PeriodPair.mem_lattice, eisensteinPair]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨-n, m + n, ?_⟩
    push_cast
    linear_combination (-(n : ℂ)) * zeta_sq
  · rintro ⟨m, n, h⟩
    refine ⟨m + n, -m, ?_⟩
    push_cast
    linear_combination (1 - zeta) * h + ((n : ℂ) - w) * zeta_sq

/-- The hexagonal lattice has vanishing weight-four invariant. -/
theorem g₂_eisensteinPair : eisensteinPair.g₂ = 0 := by
  have h := g₂_of_homothety (L := eisensteinPair) (K := eisensteinPair)
    zeta_ne_zero eisensteinPair_stable
  have hz4 : zeta ^ 4 = -zeta := by
    have h2 : zeta ^ 2 = zeta - 1 := zeta_sq
    calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
      _ = (zeta - 1) ^ 2 := by rw [h2]
      _ = zeta ^ 2 - 2 * zeta + 1 := by ring
      _ = -zeta := by rw [h2]; ring
  rw [hz4] at h
  have hzne : (-zeta) ≠ 0 := neg_ne_zero.mpr zeta_ne_zero
  have hmul : (-zeta) * eisensteinPair.g₂ = (-zeta) * ((-zeta)⁻¹ * eisensteinPair.g₂) :=
    congrArg (fun x => (-zeta) * x) h
  rw [← mul_assoc, mul_inv_cancel₀ hzne, one_mul] at hmul
  have hne : zeta + 1 ≠ 0 := by
    intro hcon
    refine zeta_im_ne_zero ?_
    have hz : zeta = -1 := by linear_combination hcon
    rw [hz]
    simp
  have hzero : (zeta + 1) * eisensteinPair.g₂ = 0 := by linear_combination -hmul
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-! ### The two special `j`-values -/

theorem latticeJInvariant_gaussianPair :
    latticeJInvariant (Quotient.mk periodLatticeSetoid gaussianPair) = 1728 := by
  have hΔ := lattice_delta_ne_zero gaussianPair
  rw [g₃_gaussianPair] at hΔ
  have hg₂ : gaussianPair.g₂ ^ 3 ≠ 0 := by
    intro hcon
    exact hΔ (by rw [hcon]; ring)
  have hg₂' : gaussianPair.g₂ ≠ 0 := fun hc => hg₂ (by rw [hc]; ring)
  rw [latticeJInvariant_mk, periodModel_j, g₃_gaussianPair,
    show (0 : ℂ) ^ 2 = 0 by ring, mul_zero, sub_zero]
  field_simp

theorem latticeJInvariant_eisensteinPair :
    latticeJInvariant (Quotient.mk periodLatticeSetoid eisensteinPair) = 0 := by
  rw [latticeJInvariant_mk, periodModel_j, g₂_eisensteinPair]
  simp

/-- The square and hexagonal lattices are not homothetic. -/
theorem gaussianPair_not_isHomothetic_eisensteinPair :
    ¬ IsHomothetic gaussianPair eisensteinPair := by
  intro h
  have := (StandardModularLatticeJRigidity.latticeJInvariant_eq_iff_isHomothetic
    gaussianPair eisensteinPair).mpr h
  rw [latticeJInvariant_gaussianPair, latticeJInvariant_eisensteinPair] at this
  norm_num at this

/-- The lattice `j`-invariant is not constant. -/
theorem latticeJInvariant_not_constant :
    ∃ x y : PeriodLatticeModuli, latticeJInvariant x ≠ latticeJInvariant y := by
  refine ⟨Quotient.mk periodLatticeSetoid gaussianPair,
    Quotient.mk periodLatticeSetoid eisensteinPair, ?_⟩
  rw [latticeJInvariant_gaussianPair, latticeJInvariant_eisensteinPair]
  norm_num

end StandardModularSpecialLatticeJValues
end VasiuICM
