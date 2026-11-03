import RequestProject.Reuse.FlatRegularPair
noncomputable section
namespace VasiuICM
example (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (x y : R)
    (hx : IsSMulRegular R x) (hy : IsSMulRegular (QuotSMulTop x R) y) :
    IsSMulRegular S (algebraMap R S x) ∧
      IsSMulRegular (QuotSMulTop (algebraMap R S x) S) (algebraMap R S y) := flat_regularPair R S x y hx hy
end VasiuICM
#print axioms VasiuICM.flat_regularPair
