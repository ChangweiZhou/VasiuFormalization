import RequestProject.Reuse.WittFiniteTargetDividedReadbacks
import RequestProject.Reuse.WittFiniteTargetFrobeniusModP
import RequestProject.Reuse.WittFiniteTargetJacobson
import RequestProject.Reuse.FrobeniusFrameData

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteFrameLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "A" => Q ⧸ m^n
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)

def wittFiniteTargetFrameData (hp : 3≤p) :
    FrobeniusFrameData p B I (wittFiniteTargetFrobenius p k n hn) where
  divided := wittFiniteTargetDividedFrobenius p k n hn hp
  image_span := wittFiniteTargetDividedFrobenius_span_range p k n hn hp
  frobenius_mod := wittFiniteTarget_frobenius_mod_p p k n hn hp
  jacobson := wittFiniteTarget_kernel_prime_le_jacobson p k n hn

theorem wittFiniteTargetFrameData_divided (hp : 3≤p) :
    (wittFiniteTargetFrameData p k n hn hp).divided = wittFiniteTargetDividedFrobenius p k n hn hp := rfl

theorem wittFiniteTargetFrameData_theta (hp : 3≤p) (z : I) :
    wittFiniteTargetFrobenius p k n hn (z:B) = (p:B)*(wittFiniteTargetFrameData p k n hn hp).divided z :=
  wittFiniteTargetDividedFrobenius_relation p k n hn hp z
end VasiuICM
