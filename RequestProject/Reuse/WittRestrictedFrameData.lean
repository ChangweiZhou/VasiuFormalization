import RequestProject.Reuse.FrobeniusFrameData
import RequestProject.Reuse.WittRestrictedFrobeniusModP
import RequestProject.Reuse.WittRestrictedJacobson
import RequestProject.Reuse.WittRestrictedFrameRelation
import RequestProject.Reuse.WittRestrictedKappaDividedCompatibility

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "B" => wittFinTwoRestrictedSubring p k
local notation "I" => RingHom.ker (wittRestrictedConstantCoeff p k)

def wittRestrictedFrameData (hp : 3 ≤ p) :
    FrobeniusFrameData p B I (wittFinTwoRestrictedFrobenius p k) where
  divided := wittRestrictedDividedFrobenius p k hp
  image_span := wittRestrictedDividedFrobenius_span_range p k hp
  frobenius_mod := wittRestricted_frobenius_mod_p p k hp
  jacobson := wittRestricted_kernel_prime_le_jacobson p k

def wittFinTwoSourceFrameData :
    FrobeniusFrameData p S (Ideal.span {E}) (wittPowerSeriesFrobenius 2 p k) :=
  principalFrobeniusFrameData_toFrame p S E (wittPowerSeriesFrobenius 2 p k) (wittFinTwoFrameData p k)

theorem wittRestrictedFrameData_divided (hp : 3 ≤ p) :
    (wittRestrictedFrameData p k hp).divided = wittRestrictedDividedFrobenius p k hp := rfl

theorem wittRestrictedFrameData_theta (hp : 3 ≤ p) (z : I) :
    wittFinTwoRestrictedFrobenius p k z = (p:B) * (wittRestrictedFrameData p k hp).divided z :=
  wittRestrictedDividedFrobenius_relation p k hp z

theorem wittRestrictedFrameData_kappa_compatibility (hp : 3 ≤ p) (z : Ideal.span {E}) :
    (wittRestrictedFrameData p k hp).divided (wittRestrictedKappaIdealElement p k z) =
      wittRestrictedComparisonMultiplier p k hp *
        wittFinTwoRestrictedKappa p k ((wittFinTwoSourceFrameData p k).divided z) :=
  wittRestrictedKappa_divided_compatibility p k hp z

end VasiuICM
