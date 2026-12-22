import RequestProject.Reuse.RegularPairPowers

noncomputable section
namespace VasiuICM

/-- A finite denominator relation for a regular pair, including zero exponents. -/
theorem regularPair_powered_denominator_unique
    {R : Type*} [CommRing R]
    (x y : R) (hx : IsSMulRegular R x) (hy : IsSMulRegular (QuotSMulTop x R) y)
    (m n : ℕ) (a b : R) (h : y ^ n * a = x ^ m * b) :
    ∃! c : R, a = x ^ m * c ∧ b = y ^ n * c := by
  have hsyz : (x ^ m) • (-b) + (y ^ n) • a = 0 := by
    simp only [smul_eq_mul, mul_neg, h, neg_add_cancel]
  obtain ⟨c, hc, huniq⟩ := regularPair_syzygy_unique
    (x ^ m) (y ^ n) (hx.pow m) ((regularPair_pow_first x y hx hy m).pow n)
    (-b) a hsyz
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · simpa only [smul_eq_mul] using! hc.2
  · simpa only [smul_eq_mul, neg_inj] using! hc.1
  · intro d hd
    apply huniq d
    constructor
    · simpa only [smul_eq_mul] using! congrArg Neg.neg hd.2
    · simpa only [smul_eq_mul] using! hd.1

end VasiuICM
#print axioms VasiuICM.regularPair_powered_denominator_unique
