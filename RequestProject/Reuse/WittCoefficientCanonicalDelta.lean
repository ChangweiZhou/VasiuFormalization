import RequestProject.Reuse.WittFinTwoCanonicalDelta
import RequestProject.Reuse.WittFrobeniusLiftTeichmuller
import RequestProject.Reuse.WittTeichmullerHomExt

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k

theorem wittCoefficient_prime_regular : IsRegular (p : W) :=
  IsRegular.of_ne_zero (WittVector.irreducible (k := k) p).ne_zero

theorem wittCoefficient_frobenius_dvd (a : W) :
    (p : W) ∣ WittVector.frobenius a - a^p := by
  apply Ideal.mem_span_singleton.mp
  rw [← WittVector.ker_constantCoeff]
  change WittVector.constantCoeff (WittVector.frobenius a - a^p) = 0
  rw [map_sub, map_pow, WittVector.frobenius_eq_map_frobenius]
  simp [WittVector.constantCoeff, WittVector.map_coeff, frobenius_def]

def wittCoefficientCanonicalDelta : W →+* WittVector p W :=
  wittFrobeniusLiftHom p W WittVector.frobenius
    (wittCoefficient_prime_regular p k) (wittCoefficient_frobenius_dvd p k)

theorem wittCoefficientCanonicalDelta_teichmuller (a : k) :
    wittCoefficientCanonicalDelta p k (WittVector.teichmuller p a) =
      WittVector.teichmuller p (WittVector.teichmuller p a) := by
  apply wittFrobeniusLiftHom_teichmuller
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
  simp only [frobenius_def, map_pow]

theorem wittCoefficientCanonicalDelta_splitting :
    (WittVector.map (WittVector.constantCoeff : W →+* k)).comp
      (wittCoefficientCanonicalDelta p k) = RingHom.id W := by
  apply wittTeichmullerHom_ext p k
  intro a
  change WittVector.map WittVector.constantCoeff
    (wittCoefficientCanonicalDelta p k (WittVector.teichmuller p a)) = _
  rw [wittCoefficientCanonicalDelta_teichmuller, WittVector.map_teichmuller]
  simp

end VasiuICM
