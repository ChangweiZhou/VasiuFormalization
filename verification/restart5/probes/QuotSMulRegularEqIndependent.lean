import RequestProject.Reuse.QuotSMulRegularEq
namespace VasiuICM
example (R : Type*) [CommRing R]
    (x x' y : R) (h : x = x')
    (hy : IsSMulRegular (QuotSMulTop x R) y) :
    IsSMulRegular (QuotSMulTop x' R) y := quotSMulTop_regular_of_eq R x x' y h hy
end VasiuICM
#print axioms VasiuICM.quotSMulTop_regular_of_eq
