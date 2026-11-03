import RequestProject.Reuse.RegularPairPoweredDenominator
namespace VasiuICM
 theorem regularPair_powered_denominator_independent
    {R : Type*} [CommRing R]
    (x y : R) (hx : IsSMulRegular R x) (hy : IsSMulRegular (QuotSMulTop x R) y)
    (m n : ℕ) (a b : R) (h : y ^ n * a = x ^ m * b) :
    ∃! c : R, a = x ^ m * c ∧ b = y ^ n * c :=
  regularPair_powered_denominator_unique x y hx hy m n a b h
 theorem regularPair_powered_denominator_zero_left
    {R : Type*} [CommRing R]
    (x y : R) (hx : IsSMulRegular R x) (hy : IsSMulRegular (QuotSMulTop x R) y)
    (n : ℕ) (a b : R) (h : y ^ n * a = x ^ 0 * b) :
    ∃! c : R, a = x ^ 0 * c ∧ b = y ^ n * c :=
  regularPair_powered_denominator_unique x y hx hy 0 n a b h
 theorem regularPair_powered_denominator_zero_right
    {R : Type*} [CommRing R]
    (x y : R) (hx : IsSMulRegular R x) (hy : IsSMulRegular (QuotSMulTop x R) y)
    (m : ℕ) (a b : R) (h : y ^ 0 * a = x ^ m * b) :
    ∃! c : R, a = x ^ m * c ∧ b = y ^ 0 * c :=
  regularPair_powered_denominator_unique x y hx hy m 0 a b h
end VasiuICM
#print axioms VasiuICM.regularPair_powered_denominator_unique
#print axioms VasiuICM.regularPair_powered_denominator_independent
#print axioms VasiuICM.regularPair_powered_denominator_zero_left
#print axioms VasiuICM.regularPair_powered_denominator_zero_right
