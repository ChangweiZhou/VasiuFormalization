import RequestProject.Reuse.WittRestrictedIdealCharPOperators
set_option pp.universes true
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
  (J : Ideal A)

def consume_wittRestrictedIdealCharPFrobenius [CharP A p] (z : wittRestrictedIdeal p A J) :
    wittRestrictedIdeal p A J := wittRestrictedIdealCharPFrobenius p A J z

def consume_wittRestrictedIdealCharPFrobenius_coe [CharP A p] (z : wittRestrictedIdeal p A J) :
    (wittRestrictedIdealCharPFrobenius p A J z : WittVector p A) = WittVector.frobenius (z : WittVector p A) := wittRestrictedIdealCharPFrobenius_coe p A J z

def consume_wittRestrictedIdealCharPFrobenius_coeff [CharP A p] (z : wittRestrictedIdeal p A J) (i : ℕ) :
    (wittRestrictedIdealCharPFrobenius p A J z : WittVector p A).coeff i = (z : WittVector p A).coeff i ^ p := wittRestrictedIdealCharPFrobenius_coeff p A J z i

def consume_wittRestrictedIdealZeroHeadDivided (z : wittRestrictedIdeal p A J) (h0 : (z : WittVector p A).coeff 0 = 0) :
    wittRestrictedIdeal p A J := wittRestrictedIdealZeroHeadDivided p A J z h0

def consume_wittRestrictedIdealZeroHeadDivided_coe (z : wittRestrictedIdeal p A J) (h0 : (z : WittVector p A).coeff 0 = 0) :
    (wittRestrictedIdealZeroHeadDivided p A J z h0 : WittVector p A) = wittKernelDividedFrobenius p A ⟨(z : WittVector p A), h0⟩ := wittRestrictedIdealZeroHeadDivided_coe p A J z h0

def consume_wittRestrictedIdealZeroHeadDivided_coeff (z : wittRestrictedIdeal p A J) (h0 : (z : WittVector p A).coeff 0 = 0) (i : ℕ) :
    (wittRestrictedIdealZeroHeadDivided p A J z h0 : WittVector p A).coeff i = (z : WittVector p A).coeff (i+1) := wittRestrictedIdealZeroHeadDivided_coeff p A J z h0 i

end VasiuICM
