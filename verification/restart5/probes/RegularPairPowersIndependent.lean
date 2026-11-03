import RequestProject.Reuse.RegularPairPowers
open scoped Pointwise
namespace VasiuICM
 theorem regularPair_pow_first_independent
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : R) (hx : IsSMulRegular M x) (hy : IsSMulRegular (QuotSMulTop x M) y)
    (m : ℕ) : IsSMulRegular (QuotSMulTop (x ^ m) M) y :=
  regularPair_pow_first x y hx hy m
 theorem regularPair_powered_saturation_independent
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : R) (hx : IsSMulRegular M x) (hy : IsSMulRegular (QuotSMulTop x M) y)
    (m n : ℕ) (a : M) (h : (y ^ n) • a ∈ (x ^ m) • (⊤ : Submodule R M)) :
    a ∈ (x ^ m) • (⊤ : Submodule R M) :=
  regularPair_powered_saturation x y hx hy m n a h
end VasiuICM
#print axioms VasiuICM.regularPair_pow_first
#print axioms VasiuICM.regularPair_powered_saturation
#print axioms VasiuICM.regularPair_pow_first_independent
#print axioms VasiuICM.regularPair_powered_saturation_independent
