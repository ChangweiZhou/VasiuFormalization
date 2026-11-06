import RequestProject.Reuse.WittCharPPTorsionZeroHead
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
def consume_wittCharP_pTorsion_mul_zeroHead (a b : WittVector p A)
    (ha : (p : WittVector p A) * a = 0)
    (hb : (WittVector.constantCoeff : WittVector p A →+* A) b = 0) :
    a * b = 0 := wittCharP_pTorsion_mul_zeroHead p A a b ha hb

end VasiuICM
