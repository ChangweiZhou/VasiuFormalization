import RequestProject.Reuse.RegularPairSyzygy
noncomputable section
namespace VasiuICM

theorem quotSMulTop_regular_of_eq (R : Type*) [CommRing R]
    (x x' y : R) (h : x = x')
    (hy : IsSMulRegular (QuotSMulTop x R) y) :
    IsSMulRegular (QuotSMulTop x' R) y := h ▸ hy
end VasiuICM
#print axioms VasiuICM.quotSMulTop_regular_of_eq
