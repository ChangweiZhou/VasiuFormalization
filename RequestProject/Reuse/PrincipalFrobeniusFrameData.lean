import RequestProject.Reuse.WittFinTwoFrameReadbacks

noncomputable section
namespace VasiuICM

/-- Concrete principal-frame data with its ring, relation and Frobenius fixed as parameters.
No window, group association, or equivalence of categories is included. -/
structure PrincipalFrobeniusFrameData (p : ℕ) (S : Type*) [CommRing S]
    (E : S) (σ : S →+* S) where
  divided : (Ideal.span {E}) →ₛₗ[σ] S
  image_span : Submodule.span S (Set.range divided) = ⊤
  frobenius_mod : ∀ a : S, σ a - a ^ p ∈ Ideal.span {(p : S)}
  jacobson : Ideal.span {E} ⊔ Ideal.span {(p : S)} ≤ Ring.jacobson S
  relation : ∀ z : Ideal.span {E}, σ (z : S) = σ E * divided z

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "σ" => wittPowerSeriesFrobenius 2 p k

def wittFinTwoFrameData : PrincipalFrobeniusFrameData p S E σ where
  divided := wittFinTwoDividedFrobenius p k
  image_span := wittFinTwoDividedFrobenius_span_range p k
  frobenius_mod := wittFinTwoFrobenius_mod_p p k
  jacobson := wittFinTwoRelation_prime_le_jacobson p k
  relation := wittFinTwoDividedFrobenius_relation p k

theorem wittFinTwoFrameData_divided :
    (wittFinTwoFrameData p k).divided = wittFinTwoDividedFrobenius p k := rfl

theorem wittFinTwoFrameData_generator :
    (wittFinTwoFrameData p k).divided (principalIdealGenerator S E) = 1 :=
  wittFinTwoDividedFrobenius_generator p k

end VasiuICM
