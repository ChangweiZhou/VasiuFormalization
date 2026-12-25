import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Nat.Cast.Basic

/-!
# Two coordinate systems for full level three

Two explicit families parametrize elliptic curves with a basis of the `3`-torsion over rings in
which `3` is a unit:

* the Katz–Mazur family used by this project: `Y² + a₁XY + a₃Y = X³`, `a₁ = 3c - 1`,
  `a₃ = -3c² - b - 3bc`, basis `(0,0)`, `(c, b + c)`, with `b³ = (b + c)³`;
* the level-three normal form (used by TauCeti): `Y² + 3μXY + (μ³ - 1)Y = X³`, basis `(0,0)`,
  `(-(μ² + μ + 1), (μ² + μ + 1)(μ - ζ))`, with `ζ² + ζ + 1 = 0`.

`LevelThreeParameter.Rel b c μ ζ` is the relation between the two parameter systems. The file proves
that it is a bijection between the two kinds of parameters (`IsKatzMazur.exists_right`,
`IsKatzMazur.eq_right`, `IsNormalForm.exists_left`, `IsNormalForm.eq_left`). The scaling factor between the curves is `u = ((ζ - 1)(μ - ζ))⁻¹`
(`Rel.a1_scaled`, `Rel.a3_eq`, `Rel.c_scaled`, `Rel.add_scaled`).
-/

namespace VasiuICM.LevelThreeParameter

variable {S : Type*} [CommRing S] {b c μ ζ : S}

/-- The Katz–Mazur parameters: the level relation with its trivial factor `c` removed, and the units
inverted in the coordinate ring. -/
structure IsKatzMazur (b c : S) : Prop where
  conic : 3 * b ^ 2 + 3 * b * c + c ^ 2 = 0
  isUnit_c : IsUnit c
  isUnit_a3 : IsUnit (-3 * c ^ 2 - b - 3 * b * c)
  isUnit_sf : IsUnit ((3 * c - 1) ^ 3 - 27 * (-3 * c ^ 2 - b - 3 * b * c))

/-- The parameters of the level-three normal form. -/
structure IsNormalForm (μ ζ : S) : Prop where
  zeta : ζ ^ 2 + ζ + 1 = 0
  isUnit_mu : IsUnit (μ ^ 3 - 1)

/-- The relation between the two parameter systems. -/
structure Rel (b c μ ζ : S) : Prop where
  zeta : ζ ^ 2 + ζ + 1 = 0
  b_eq : b = ζ * (b + c)
  mu_eq : μ * (3 * ζ * c - 1) = ζ ^ 2 * (3 * c - 1)

theorem Rel.map {T : Type*} [CommRing T] (f : S →+* T) (h : Rel b c μ ζ) :
    Rel (f b) (f c) (f μ) (f ζ) where
  zeta := by simpa [map_ofNat] using congrArg f h.zeta
  b_eq := by simpa [map_ofNat] using congrArg f h.b_eq
  mu_eq := by simpa [map_ofNat] using congrArg f h.mu_eq

theorem IsKatzMazur.map {T : Type*} [CommRing T] (f : S →+* T) (h : IsKatzMazur b c) :
    IsKatzMazur (f b) (f c) where
  conic := by simpa [map_ofNat] using congrArg f h.conic
  isUnit_c := h.isUnit_c.map f
  isUnit_a3 := by simpa [map_ofNat] using h.isUnit_a3.map f
  isUnit_sf := by simpa [map_ofNat] using h.isUnit_sf.map f

theorem IsNormalForm.map {T : Type*} [CommRing T] (f : S →+* T) (h : IsNormalForm μ ζ) :
    IsNormalForm (f μ) (f ζ) where
  zeta := by simpa [map_ofNat] using congrArg f h.zeta
  isUnit_mu := by simpa [map_ofNat] using h.isUnit_mu.map f

theorem Rel.c_eq (h : Rel b c μ ζ) : c = (1 - ζ) * (b + c) := by
  linear_combination -h.b_eq

theorem IsKatzMazur.isUnit_add (h : IsKatzMazur b c) : IsUnit (b + c) := by
  have : (b + c) * (-3 * b) = c ^ 2 := by linear_combination -h.conic
  exact isUnit_of_mul_isUnit_left (this ▸ h.isUnit_c.pow 2)

/-- `3ζc - 1` is a unit: its cube is `a₁³ - 27a₃`. -/
theorem IsKatzMazur.isUnit_factor (h : IsKatzMazur b c) (hz : ζ ^ 2 + ζ + 1 = 0)
    (hb : b = ζ * (b + c)) : IsUnit (3 * ζ * c - 1) := by
  obtain ⟨y, hy⟩ : ∃ y, y = b + c := ⟨_, rfl⟩
  have hc : c = (1 - ζ) * y := by
    rw [hy]; linear_combination -hb
  have hb' : b = ζ * y := by rw [hy]; exact hb
  have key : (3 * ζ * c - 1) ^ 3 = (3 * c - 1) ^ 3 - 27 * (-3 * c ^ 2 - b - 3 * b * c) := by
    rw [hc, hb']
    linear_combination (-27*y^3*ζ^4 + 108*y^3*ζ^3 - 162*y^3*ζ^2 + 108*y^3*ζ - 27*y^3 - 27*y^2*ζ^2 + 81*y^2*ζ - 54*y^2 - 9*y) * hz
  exact (isUnit_pow_iff three_ne_zero).mp (key ▸ h.isUnit_sf)

theorem IsKatzMazur.eq_right (h : IsKatzMazur b c) {μ' ζ' : S} (h₁ : Rel b c μ ζ)
    (h₂ : Rel b c μ' ζ') : μ = μ' ∧ ζ = ζ' := by
  have hζ : ζ = ζ' := h.isUnit_add.mul_right_cancel (h₁.b_eq.symm.trans h₂.b_eq)
  subst hζ
  exact ⟨(h.isUnit_factor h₁.zeta h₁.b_eq).mul_right_cancel (h₁.mu_eq.trans h₂.mu_eq.symm), rfl⟩

/-- **From Katz–Mazur parameters to the normal form.** -/
theorem IsKatzMazur.exists_right (h : IsKatzMazur b c) (h3 : IsUnit (3 : S)) :
    ∃ μ ζ : S, IsNormalForm μ ζ ∧ Rel b c μ ζ := by
  obtain ⟨v, hv⟩ := h.isUnit_add.exists_right_inv
  have hz : (b * v) ^ 2 + b * v + 1 = 0 := by
    linear_combination v ^ 2 * h.conic - (b * v + (b + c) * v + 1) * hv
  have hb : b = b * v * (b + c) := by linear_combination -b * hv
  generalize b * v = ζ at hz hb
  obtain ⟨w, hw⟩ := (h.isUnit_factor hz hb).exists_right_inv
  have hmu : ζ ^ 2 * (3 * c - 1) * w * (3 * ζ * c - 1) = ζ ^ 2 * (3 * c - 1) := by
    linear_combination ζ ^ 2 * (3 * c - 1) * hw
  refine ⟨ζ ^ 2 * (3 * c - 1) * w, ζ, ⟨hz, ?_⟩, hz, hb, hmu⟩
  obtain ⟨y, hy⟩ : ∃ y, y = b + c := ⟨_, rfl⟩
  have hb' : b = ζ * y := by rw [hy]; exact hb
  have hc : c = (1 - ζ) * y := by linear_combination -hy - hb'
  have key : (ζ ^ 2 * (3 * c - 1)) ^ 3 - (3 * ζ * c - 1) ^ 3 =
      27 * (-3 * c ^ 2 - b - 3 * b * c) := by
    rw [hc, hb']
    linear_combination (-27*y^3*ζ^7 + 108*y^3*ζ^6 - 162*y^3*ζ^5 + 108*y^3*ζ^4 - 27*y^3*ζ^3 - 27*y^2*ζ^6 + 81*y^2*ζ^5 - 81*y^2*ζ^4 + 108*y^2*ζ^2 - 162*y^2*ζ + 81*y^2 - 9*y*ζ^5 + 18*y*ζ^4 - 9*y*ζ^3 - 9*y*ζ^2 + 18*y*ζ - ζ^4 + ζ^3 - ζ + 1) * hz
  have key' : ((ζ ^ 2 * (3 * c - 1) * w) ^ 3 - 1) * (3 * ζ * c - 1) ^ 3 =
      3 ^ 3 * (-3 * c ^ 2 - b - 3 * b * c) := by
    rw [sub_mul, ← mul_pow, hmu, one_mul, key]
    norm_num
  exact isUnit_of_mul_isUnit_left (key' ▸ (h3.pow 3).mul h.isUnit_a3)

theorem isUnit_sub_of_isNormalForm (h : IsNormalForm μ ζ) :
    IsUnit (μ - ζ) ∧ IsUnit (μ - ζ ^ 2) := by
  have key : (μ - 1) * (μ - ζ) * (μ - ζ ^ 2) = μ ^ 3 - 1 := by
    linear_combination (ζ*μ - ζ - μ^2 + 1) * h.zeta
  have hu := key ▸ h.isUnit_mu
  exact ⟨isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu), isUnit_of_mul_isUnit_right hu⟩

/-- `ζ` and `1 - ζ` are units when `3` is. -/
theorem isUnit_zeta_mul (hz : ζ ^ 2 + ζ + 1 = 0) (h3 : IsUnit (3 : S)) :
    IsUnit ζ ∧ IsUnit (1 - ζ) := by
  constructor
  · exact IsUnit.of_mul_eq_one (-ζ - 1) (by linear_combination -hz)
  · have : (1 - ζ) * (2 + ζ) = 3 := by linear_combination (-1) * hz
    exact isUnit_of_mul_isUnit_left (this ▸ h3)

/-- The linear equation for `y = b + c` contained in `Rel`. -/
theorem Rel.linear (h : Rel b c μ ζ) (h3 : IsUnit (3 : S)) :
    9 * (b + c) * (μ - ζ) + (2 * ζ + 1) * (μ - ζ ^ 2) = 0 := by
  obtain ⟨h₁, h₂⟩ := isUnit_zeta_mul h.zeta h3
  obtain ⟨y, hy⟩ : ∃ y, y = b + c := ⟨_, rfl⟩
  have hc : c = (1 - ζ) * y := by rw [hy]; exact h.c_eq
  rw [← hy]
  have hmu := h.mu_eq
  rw [hc] at hmu
  apply (h₁.mul h₂).mul_left_cancel
  linear_combination 3 * hmu - (-2*ζ^3 + 3*ζ^2 + 2*ζ*μ - 3*μ) * h.zeta

theorem IsNormalForm.eq_left (h : IsNormalForm μ ζ) (h3 : IsUnit (3 : S)) {b' c' : S}
    (h₁ : Rel b c μ ζ) (h₂ : Rel b' c' μ ζ) : b = b' ∧ c = c' := by
  have h9 : IsUnit (9 * (μ - ζ)) := by
    have : (9 : S) = 3 ^ 2 := by norm_num
    exact (this ▸ h3.pow 2).mul (isUnit_sub_of_isNormalForm h).1
  have hy : b + c = b' + c' := h9.mul_left_cancel (by
    linear_combination h₁.linear h3 - h₂.linear h3)
  exact ⟨by rw [h₁.b_eq, h₂.b_eq, hy], by rw [h₁.c_eq, h₂.c_eq, hy]⟩

/-- The scaling between the two curves: with `u⁻¹ = (ζ - 1)(μ - ζ)`, the coefficients `a₁`, `a₃` and
the coordinates of the second basis point of the Katz–Mazur curve are `u·3μ`, `u³(μ³ - 1)`,
`-u²(μ² + μ + 1)`, `u³(μ² + μ + 1)(μ - ζ)`; stated without denominators. -/
theorem Rel.a3_eq (h : Rel b c μ ζ) (h3 : IsUnit (3 : S)) :
    (-3 * c ^ 2 - b - 3 * b * c) * (μ - ζ) ^ 3 * (ζ - 1) ^ 3 = μ ^ 3 - 1 := by
  have hR := h.linear h3
  obtain ⟨y, hy⟩ : ∃ y, y = b + c := ⟨_, rfl⟩
  have hc : c = (1 - ζ) * y := by rw [hy]; exact h.c_eq
  have hb : b = ζ * y := by rw [hy]; exact h.b_eq
  rw [← hy] at hR
  have h81 : IsUnit (81 : S) := by
    have : (81 : S) = 3 ^ 4 := by norm_num
    exact this ▸ h3.pow 4
  apply h81.mul_left_cancel
  rw [hc, hb]
  linear_combination (27*y*ζ^6 - 54*y*ζ^5*μ - 108*y*ζ^5 + 27*y*ζ^4*μ^2 + 216*y*ζ^4*μ + 162*y*ζ^4 - 108*y*ζ^3*μ^2 - 324*y*ζ^3*μ - 108*y*ζ^3 + 162*y*ζ^2*μ^2 + 216*y*ζ^2*μ + 27*y*ζ^2 - 108*y*ζ*μ^2 - 54*y*ζ*μ + 27*y*μ^2 - 6*ζ^8 + 6*ζ^7*μ + 21*ζ^7 - 15*ζ^6*μ - 33*ζ^6 - 6*ζ^5*μ^2 + 21*ζ^5*μ + 33*ζ^5 + 12*ζ^4*μ^2 - 36*ζ^4*μ - 21*ζ^4 + 3*ζ^3*μ^2 + 42*ζ^3*μ + 6*ζ^3 - 21*ζ^2*μ^2 - 21*ζ^2*μ + 15*ζ*μ^2 + 3*ζ*μ - 3*μ^2) * hR + (-12*ζ^9 + 12*ζ^8*μ + 48*ζ^8 - 24*ζ^7*μ - 81*ζ^7 - 24*ζ^6*μ^2 + 3*ζ^6*μ + 66*ζ^6 + 66*ζ^5*μ^2 + 15*ζ^5*μ + 6*ζ^5 + 12*ζ^4*μ^3 - 51*ζ^4*μ^2 - 3*ζ^4*μ - 81*ζ^4 - 30*ζ^3*μ^3 - 3*ζ^3*μ^2 - 3*ζ^3*μ + 81*ζ^3 + 15*ζ^2*μ^2 + 69*ζ*μ^3 - 3*ζ*μ^2 - 81*ζ - 78*μ^3 + 81) * h.zeta

theorem Rel.a1_scaled (h : Rel b c μ ζ) (h3 : IsUnit (3 : S)) :
    (ζ - 1) * (μ - ζ) * (3 * c - 1) = 3 * μ := by
  have hR := h.linear h3
  obtain ⟨y, hy⟩ : ∃ y, y = b + c := ⟨_, rfl⟩
  have hc : c = (1 - ζ) * y := by rw [hy]; exact h.c_eq
  rw [← hy] at hR
  apply h3.mul_left_cancel
  rw [hc]
  linear_combination (-ζ^2 + 2*ζ - 1) * hR +
    (-2*ζ^3 + 5*ζ^2 + 2*ζ*μ - 3*ζ - 5*μ) * h.zeta

theorem Rel.c_scaled (h : Rel b c μ ζ) (h3 : IsUnit (3 : S)) :
    c * ((ζ - 1) * (μ - ζ)) ^ 2 = -(μ ^ 2 + μ + 1) := by
  have hR := h.linear h3
  obtain ⟨y, hy⟩ : ∃ y, y = b + c := ⟨_, rfl⟩
  have hc : c = (1 - ζ) * y := by rw [hy]; exact h.c_eq
  rw [← hy] at hR
  have h9 : IsUnit (9 : S) := by
    have : (9 : S) = 3 ^ 2 := by norm_num
    exact this ▸ h3.pow 2
  apply h9.mul_left_cancel
  rw [hc]
  linear_combination (ζ^4 - ζ^3*μ - 3*ζ^3 + 3*ζ^2*μ + 3*ζ^2 - 3*ζ*μ - ζ + μ) * hR +
    (2*ζ^5 - 2*ζ^4*μ - 7*ζ^4 + 5*ζ^3*μ + 8*ζ^3 + 2*ζ^2*μ^2 - ζ^2*μ - 7*ζ*μ^2 - 8*ζ*μ - 9*ζ + 8*μ^2 + 9*μ + 9) * h.zeta

theorem Rel.add_scaled (h : Rel b c μ ζ) (h3 : IsUnit (3 : S)) :
    (b + c) * ((ζ - 1) * (μ - ζ)) ^ 3 = (μ ^ 2 + μ + 1) * (μ - ζ) := by
  have hR := h.linear h3
  obtain ⟨y, hy⟩ : ∃ y, y = b + c := ⟨_, rfl⟩
  have hc : c = (1 - ζ) * y := by rw [hy]; exact h.c_eq
  rw [← hy] at hR ⊢
  have h9 : IsUnit (9 : S) := by
    have : (9 : S) = 3 ^ 2 := by norm_num
    exact this ▸ h3.pow 2
  apply h9.mul_left_cancel
  linear_combination (ζ^5 - 2*ζ^4*μ - 3*ζ^4 + ζ^3*μ^2 + 6*ζ^3*μ + 3*ζ^3 - 3*ζ^2*μ^2 - 6*ζ^2*μ - ζ^2 + 3*ζ*μ^2 + 2*ζ*μ - μ^2) * hR +
    (2*ζ^6 - 4*ζ^5*μ - 7*ζ^5 + 2*ζ^4*μ^2 + 12*ζ^4*μ + 8*ζ^4 - 3*ζ^3*μ^2 - 9*ζ^3*μ - 2*ζ^2*μ^3 - 6*ζ^2*μ^2 - 8*ζ^2*μ - 9*ζ^2 + 7*ζ*μ^3 + 16*ζ*μ^2 + 18*ζ*μ + 9*ζ - 8*μ^3 - 9*μ^2 - 9*μ) * h.zeta

/-- **From the normal form to Katz–Mazur parameters.** -/
theorem IsNormalForm.exists_left (h : IsNormalForm μ ζ) (h3 : IsUnit (3 : S)) :
    ∃ b c : S, IsKatzMazur b c ∧ Rel b c μ ζ := by
  obtain ⟨hu₁, hu₂⟩ := isUnit_sub_of_isNormalForm h
  obtain ⟨-, hz₂⟩ := isUnit_zeta_mul h.zeta h3
  obtain ⟨v, hv⟩ := hu₁.exists_right_inv
  obtain ⟨t, ht⟩ := h3.exists_right_inv
  obtain ⟨y, hy⟩ : ∃ y, y = -(2 * ζ + 1) * (μ - ζ ^ 2) * t ^ 2 * v := ⟨_, rfl⟩
  have hR : 9 * y * (μ - ζ) + (2 * ζ + 1) * (μ - ζ ^ 2) = 0 := by
    rw [hy]
    linear_combination (-(2 * ζ + 1) * (μ - ζ ^ 2) * 9 * t ^ 2) * hv -
      (2 * ζ + 1) * (μ - ζ ^ 2) * (3 * t + 1) * ht
  have hmu : μ * (3 * ζ * ((1 - ζ) * y) - 1) = ζ ^ 2 * (3 * ((1 - ζ) * y) - 1) := by
    apply h3.mul_left_cancel
    linear_combination ζ * (1 - ζ) * hR + (-2*ζ^3 + 3*ζ^2 + 2*ζ*μ - 3*μ) * h.zeta
  have hrel : Rel (ζ * y) ((1 - ζ) * y) μ ζ := ⟨h.zeta, by ring, hmu⟩
  have hdisc : IsUnit (2 * ζ + 1) := by
    have : (2 * ζ + 1) * (-(2 * ζ + 1)) = 3 := by linear_combination (-(4)) * h.zeta
    exact isUnit_of_mul_isUnit_left (this ▸ h3)
  have hyu : IsUnit y := by
    have : y * (-9 * (μ - ζ)) = (2 * ζ + 1) * (μ - ζ ^ 2) := by linear_combination -hR
    exact isUnit_of_mul_isUnit_left (this ▸ hdisc.mul hu₂)
  have hE : IsUnit (3 * ζ * ((1 - ζ) * y) - 1) := by
    have hzz : IsUnit (ζ - ζ ^ 2) := by
      have : ζ - ζ ^ 2 = ζ * (1 - ζ) := by ring
      exact this ▸ (isUnit_zeta_mul h.zeta h3).1.mul hz₂
    have : (3 * ζ * ((1 - ζ) * y) - 1) * (μ - ζ) = ζ - ζ ^ 2 := by
      apply h3.mul_left_cancel
      linear_combination ζ * (1 - ζ) * hR + (-2*ζ^3 + 3*ζ^2 + 2*ζ*μ - 3*μ) * h.zeta
    exact isUnit_of_mul_isUnit_left (this ▸ hzz)
  refine ⟨ζ * y, (1 - ζ) * y, ⟨?_, hz₂.mul hyu, ?_, ?_⟩, hrel⟩
  · linear_combination (y^2) * h.zeta
  · have := hrel.a3_eq h3
    rw [mul_assoc] at this
    exact isUnit_of_mul_isUnit_left (this ▸ h.isUnit_mu)
  · have key : (3 * ζ * ((1 - ζ) * y) - 1) ^ 3 = (3 * ((1 - ζ) * y) - 1) ^ 3 -
        27 * (-3 * ((1 - ζ) * y) ^ 2 - ζ * y - 3 * (ζ * y) * ((1 - ζ) * y)) := by
      linear_combination (-27*y^3*ζ^4 + 108*y^3*ζ^3 - 162*y^3*ζ^2 + 108*y^3*ζ - 27*y^3 - 27*y^2*ζ^2 + 81*y^2*ζ - 54*y^2 - 9*y) * h.zeta
    exact key ▸ hE.pow 3

end VasiuICM.LevelThreeParameter
#print axioms VasiuICM.LevelThreeParameter.IsKatzMazur.exists_right
#print axioms VasiuICM.LevelThreeParameter.IsNormalForm.exists_left
