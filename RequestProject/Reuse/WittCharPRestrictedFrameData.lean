import RequestProject.Reuse.FrobeniusFrameData
import RequestProject.Reuse.WittCharPRestrictedQuotient
import RequestProject.Reuse.WittCharPRestrictedJacobson
import RequestProject.Reuse.WittCharPRestrictedFrobeniusModP

/-! The existing algebraic frame record on the canonical characteristic-p restricted Witt ring. -/
noncomputable section
universe uA uK
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]
variable (A : Type uA) [CommRing A] [CharP A p]
variable (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
variable (ρ : A →+* k) (hρ : Function.Surjective ρ)
variable (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
local notation "B" => wittCharPRestrictedSubring p A k ρ hρ N hN
local notation "I" => RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)
local notation "F" => wittCharPRestrictedFrobenius p A k ρ hρ N hN

/-- All four fields of the existing record are discharged on the original ring and ideal. -/
def wittCharPRestrictedFrameData : FrobeniusFrameData p B I F where
  divided := wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN
  image_span := wittCharPRestrictedDividedFrobenius_span_range p A k ρ hρ N hN
  frobenius_mod := wittCharPRestricted_frobenius_mod_p p A k ρ hρ N hN
  jacobson := wittCharPRestricted_kernel_prime_le_jacobson p A k ρ hρ N hN

theorem wittCharPRestrictedFrameData_divided :
    (wittCharPRestrictedFrameData p A k ρ hρ N hN).divided =
      wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN := rfl

/-- The native theta relation is retained separately; theta is not a field of the record. -/
theorem wittCharPRestrictedFrameData_theta (z : I) :
    F (z : B) = (p : B) * (wittCharPRestrictedFrameData p A k ρ hρ N hN).divided z :=
  wittCharPRestrictedDividedFrobenius_relation p A k ρ hρ N hN z

def wittCharPRestrictedFrameQuotient : B ⧸ I ≃+* A :=
  wittCharPRestrictedQuotientEquiv p A k ρ hρ N hN

theorem wittCharPRestrictedFrameQuotient_mk (w : B) :
    wittCharPRestrictedFrameQuotient p A k ρ hρ N hN (Ideal.Quotient.mk I w) =
      wittCharPRestrictedConstantCoeff p A k ρ hρ N hN w := rfl

theorem wittCharPRestrictedFrameQuotient_symm (a : A) :
    (wittCharPRestrictedFrameQuotient p A k ρ hρ N hN).symm a =
      Ideal.Quotient.mk I (wittCharPRestrictedHeadLift p A k ρ hρ N hN a) :=
  wittCharPRestrictedQuotientEquiv_symm p A k ρ hρ N hN a

theorem wittCharPRestrictedFrameData_VOne :
    (wittCharPRestrictedFrameData p A k ρ hρ N hN).divided
      (wittCharPRestrictedVElement p A k ρ hρ N hN 1) = 1 :=
  wittCharPRestrictedDividedFrobenius_VOne p A k ρ hρ N hN
end VasiuICM
