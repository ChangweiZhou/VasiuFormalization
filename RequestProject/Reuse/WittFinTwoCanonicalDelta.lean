import RequestProject.Reuse.WittFrobeniusLiftReadbacks
import RequestProject.Reuse.WittFinTwoDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittFinTwo_prime_regular : IsRegular (p : S) := by
  letI : IsDomain S := wittFinTwo_isDomain p k
  apply IsRegular.of_ne_zero
  intro h
  have hc := congrArg (MvPowerSeries.constantCoeff : S →+* WittVector p k) h
  exact (WittVector.irreducible (k := k) p).ne_zero (by simpa only [map_natCast, map_zero] using! hc)

theorem wittFinTwo_frobenius_dvd (a : S) : (p : S) ∣ σ a - a^p :=
  Ideal.mem_span_singleton.mp (wittFinTwoFrobenius_mod_p p k a)

def wittFinTwoCanonicalDelta : S →+* WittVector p S :=
  wittFrobeniusLiftHom p S σ (wittFinTwo_prime_regular p k) (wittFinTwo_frobenius_dvd p k)

theorem wittFinTwoCanonicalDelta_ghost (a : S) (n : ℕ) :
    WittVector.ghostComponent n (wittFinTwoCanonicalDelta p k a) = σ^[n] a :=
  wittFrobeniusLiftHom_ghost p S σ (wittFinTwo_prime_regular p k)
    (wittFinTwo_frobenius_dvd p k) a n

theorem wittFinTwoCanonicalDelta_coeff_zero (a : S) :
    (wittFinTwoCanonicalDelta p k a).coeff 0 = a :=
  wittFrobeniusLiftHom_coeff_zero p S σ (wittFinTwo_prime_regular p k)
    (wittFinTwo_frobenius_dvd p k) a

theorem wittFinTwoCanonicalDelta_injective : Function.Injective (wittFinTwoCanonicalDelta p k) :=
  wittFrobeniusLiftHom_injective p S σ (wittFinTwo_prime_regular p k)
    (wittFinTwo_frobenius_dvd p k)

theorem wittFinTwoCanonicalDelta_frobenius (a : S) :
    WittVector.frobenius (wittFinTwoCanonicalDelta p k a) = wittFinTwoCanonicalDelta p k (σ a) :=
  wittFrobeniusLiftHom_frobenius p S σ (wittFinTwo_prime_regular p k)
    (wittFinTwo_frobenius_dvd p k) a

end VasiuICM
